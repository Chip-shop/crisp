#!/usr/bin/env python3
"""HWMCC'25 evaluation harness for Crisp (Spec 53): safety, bit-vector and array tracks.

  hwmcc25.py run    --dataset DIR --out DIR [--published DIR] [--files TSV | --tracks T,...] [--configs C1,...] [--timeout S]
                    [--jobs N] [--mem GIB] [--threads N] [--only-unsolved PREV_OUT] [--max-wall S]
  hwmcc25.py report --out DIR --published DIR [--timeout S]
  hwmcc25.py controls --out DIR --published DIR        (negative controls: contradiction check, witness replay)

Every (file, configuration) pair is one job. A job runs `hwmcc25.py exec JOB_DIR` under the memory limiter
(systemd-run --user with MemoryMax and no swap, or `--limiter none`); the job writes result.json with the verdict
(sat, unsat, unknown), wall time, peak memory of the whole job, and the witness replay outcome. `run` skips jobs
that already have result.json, so an interrupted pass resumes.
"""
from collections import Counter
import argparse, csv, json, os, re, shutil, signal, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from threading import Event, Lock

TRACKS = {'bitlevel/safety': 'aig', 'wordlevel/bv': 'btor2', 'wordlevel/array': 'btor2'}
HUGE = 1000000000   # bound for engines that deepen internally (pono ind, btormc --kind)

# Configuration -> (formats, description). Crisp configurations go through Spec 50 model tasks.
CONFIGS = {
    'C1': ({'aig', 'btor2'}, 'Crisp mode pdr (EBMC new IC3, bit level; level word is rejected)'),
    'C2': ({'aig', 'btor2'}, 'Crisp mode kind, depth 1, 2, 4, ... until the timeout (level auto on AIGER, word on BTOR2)'),
    'C3': ({'aig', 'btor2'}, 'Crisp mode bmc, depth 1, 2, 4, ... until the timeout (level bit on AIGER, word on BTOR2)'),
    'R1': ({'aig'}, 'yosys-abc pdr (after aigunconstraint; logic; undc; strash; zero)'),
    'R2i': ({'btor2'}, 'pono -e ic3bits'),
    'R2k': ({'btor2'}, 'pono -e ind'),
    'R3': ({'btor2'}, 'btormc --kind'),
    'R4': ({'aig'}, 'nuXmv check_invar_ic3 on AIGER (comparison only, user-installed)'),
}


def tool(args, name):
    return str(Path(args.get('bin') or '') / name) if args.get('bin') else name


def timed(cmd, budget, cwd, out, err):
    """Run cmd with a wall budget; return (rc, seconds). rc 124 means the budget ran out."""
    t0 = time.monotonic()
    with open(out, 'w') as o, open(err, 'w') as e:
        child = subprocess.Popen(cmd, cwd=cwd, stdout=o, stderr=e, start_new_session=True)
        try:
            rc = child.wait(timeout=max(0.01, budget))
        except subprocess.TimeoutExpired:
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            child.wait()
            rc = 124
    return rc, time.monotonic() - t0


# ---------------------------------------------------------------- engines (each returns verdict, detail, witness)

CRISP_LINE = re.compile(r'^\s+(\S+)\s+(proved|passed|refuted|unknown)\s+([\d.]+) s\s+(.*)$')


def crisp(job, d, mode, depth, level, budget):
    salt = ['[options]', f'mode {mode}']
    if depth: salt.append(f'depth {depth}')
    if level: salt.append(f'level {level}')
    salt += ['[resource]', f'timeout {max(1, int(budget))}', f"thread {job['threads']}"]
    if job.get('ram'): salt.append(f"ram {job['ram']}G")   # a solver out of memory ends unknown with a reason, not a scope kill
    salt += ['[files]', job['model'], '']
    (d / 'task.salt').write_text('\n'.join(salt))
    shutil.rmtree(d / 'crisp-out', ignore_errors=True)
    rc, _ = timed([job['crisp'], 'task.salt'], budget + 15, d, d / 'crisp.out', d / 'crisp.err')
    lines = [CRISP_LINE.match(l) for l in (d / 'crisp.out').read_text(errors='replace').splitlines()]
    st = [m.group(2) for m in lines if m]
    detail = f'crisp exit {rc}; ' + '; '.join(f'{m.group(1)} {m.group(2)} {m.group(4)[:80]}' for m in lines if m)
    if not st or rc not in (0, 1, 3):
        return 'unknown', detail + ' ' + (d / 'crisp.err').read_text(errors='replace')[-200:].strip(), None
    if 'refuted' in st: return 'sat', detail, None   # Crisp writes VCD only: no AIGER/BTOR2 witness
    if mode != 'bmc' and rc == 0 and all(s == 'proved' for s in st): return 'unsat', detail, None
    return 'unknown', detail, None


def crisp_deepen(job, d, mode, level, deadline):
    depth, last = 1, ('unknown', 'no run', None)
    steps = Path(tempfile.mkdtemp(prefix='steps-', dir=d))
    while time.monotonic() < deadline - 1:
        v = crisp(job, d, mode, depth, level, deadline - time.monotonic())
        step = steps / f'depth-{depth}'
        step.mkdir()
        for name in ('task.salt', 'crisp.out', 'crisp.err'):
            shutil.copyfile(d / name, step / name)
        last = (v[0], f'depth {depth}: {v[1]}', v[2])
        if v[0] != 'unknown' or not v[1].startswith(('crisp exit 0;', 'crisp exit 3;')): break
        depth *= 2
    return last


def abc_pdr(job, d, budget):
    # Plain `read` takes AIGER 1.9 constraints for properties and zeroes don't-care initial values, so fold the
    # constraints first (aigunconstraint) and free the don't-care latches (undc). The CEX then belongs to the
    # transformed network, so it is not replayed on the original model.
    t0 = time.monotonic()
    rc, _ = timed([tool(job, 'aigunconstraint'), job['model'], str(d / 'folded.aig')], budget, d, d / 'fold.out', d / 'fold.err')
    if rc != 0 or not (d / 'folded.aig').exists(): return 'unknown', f'aigunconstraint rc {rc}', None
    left = budget - (time.monotonic() - t0)
    cmd = [tool(job, 'yosys-abc'), '-c', "read folded.aig; logic; undc; strash; zero; print_stats; "
           f"pdr -T {max(1, int(left) - 5)}; print_status"]
    rc, _ = timed(cmd, left, d, d / 'engine.out', d / 'engine.err')
    (d / 'folded.aig').unlink(missing_ok=True)
    out = (d / 'engine.out').read_text(errors='replace')
    m = re.search(r'^Output (\d+) of miter .* was asserted in frame (\d+)', out, re.M)
    if rc == 0 and m: return 'sat', f'abc rc {rc}: output {m.group(1)} frame {m.group(2)}', None
    if rc == 0 and re.search(r'^Property proved', out, re.M): return 'unsat', f'abc rc {rc}', None
    last = [l for l in out.splitlines() if l.strip()][-1:] or ['']
    return 'unknown', f'abc rc {rc}: {last[0][:120]}', None


def btor_out(d, name, rc):
    """pono and btormc print sat/unsat first, then (sat) a BTOR2 witness ending in '.'."""
    out = (d / 'engine.out').read_text(errors='replace').splitlines()
    first = next((l.strip() for l in out if l.strip()), '')
    if rc == 124 or rc < 0: return 'unknown', f'{name}: exit {rc}', None
    if first == 'unsat': return 'unsat', name, None
    if first == 'sat':
        start = next((i for i, l in enumerate(out) if l.strip() == 'sat'), None)
        wit = out[start:]
        if any(l.strip() for l in wit[1:]):
            end = next((i + 1 for i, l in enumerate(wit) if l.strip() == '.'), len(wit))
            w = d / 'witness.btorwit'
            w.write_text('\n'.join(wit[:end]) + '\n')
            return 'sat', name, w
        return 'sat', name + ' (no witness printed)', None
    return 'unknown', f'{name}: {first[:120]}', None


def pono(job, d, engine, budget):
    rc, _ = timed([tool(job, 'pono'), '-e', engine, '-k', str(HUGE), '--witness', job['model']], budget, d,
                  d / 'engine.out', d / 'engine.err')
    return btor_out(d, f'pono {engine}', rc)


def btormc(job, d, budget):
    rc, _ = timed([tool(job, 'btormc'), '--kind', '-kmax', str(HUGE), job['model']], budget, d,
                  d / 'engine.out', d / 'engine.err')
    return btor_out(d, 'btormc --kind', rc)


def nuxmv(job, d, budget):
    (d / 'nuxmv.cmd').write_text(f"set on_failure_script_quits 1\nread_aiger_model -i {job['model']}\nflatten_hierarchy\n"
                                 "encode_variables\nbuild_boolean_model\ncheck_invar_ic3\nquit\n")
    rc, _ = timed([job.get('nuxmv') or 'nuXmv', '-source', 'nuxmv.cmd'], budget, d, d / 'engine.out', d / 'engine.err')
    out = (d / 'engine.out').read_text(errors='replace')
    if rc == 0 and re.search(r'-- invariant .* is false', out): return 'sat', f'nuxmv rc {rc} (no AIGER witness)', None
    if rc == 0 and re.search(r'-- invariant .* is true', out): return 'unsat', f'nuxmv rc {rc}', None
    return 'unknown', f'nuxmv rc {rc}', None


def replay(job, d, w):
    """Replay the witness, distinguishing a tool crash from rejection."""
    if not w: return 'none'
    if job['fmt'] == 'btor2' and w.read_text().rstrip().split('\n')[-1].strip() != '.':
        return 'fail: unterminated BTOR2 witness'
    sim = 'aigsim' if job['fmt'] == 'aig' else 'btorsim'
    try:
        rc, _ = timed([tool(job, sim), '-c', job['model'], str(w)], 600, d, d / 'replay.out', d / 'replay.err')
    except OSError as e:
        return f'fail: could not run {sim}: {e}'
    if rc < 0:
        return f'replay tool crash: {sim} signal {-rc}'
    if rc in (124, 126, 127):
        return f'fail: {sim} did not complete (exit {rc})'
    text = ((d / 'replay.out').read_text(errors='replace') + (d / 'replay.err').read_text(errors='replace')).strip()
    return 'pass' if rc == 0 and not re.search(r'error|fail|not', text, re.I) else f'fail: rejected (exit {rc}) {text[-160:]}'


def cgroup_file(name):
    cg = next(l.split(':', 2)[2].strip() for l in Path('/proc/self/cgroup').read_text().splitlines() if l.startswith('0::'))
    return Path(f'/sys/fs/cgroup{cg}/{name}').read_text()


def peak_bytes():
    try:
        return int(cgroup_file('memory.peak'))
    except (OSError, StopIteration):
        import resource
        return resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss * 1024


def oom_kills():
    try:
        ev = dict(l.split() for l in cgroup_file('memory.events').splitlines())
        return int(ev.get('oom_kill', 0))
    except (OSError, StopIteration):
        return None


def write_result(d, result):
    tmp = d / 'result.tmp'
    tmp.write_text(json.dumps(result, indent=1) + '\n')
    tmp.replace(d / 'result.json')


def exec_job(d):
    d = Path(d); job = json.loads((d / 'job.json').read_text()); c, T = job['config'], job['timeout']
    (d / 'tmp').mkdir(exist_ok=True)
    os.environ['TMPDIR'] = str(d / 'tmp')
    limit = job.get('mem_limit_gib')
    if limit is not None:
        caps = {name: cgroup_file(name).strip() for name in ('memory.max', 'memory.swap.max')}
        if caps != {'memory.max': str(limit * 2**30), 'memory.swap.max': '0'}:
            raise SystemExit(f'unexpected cgroup limits: {caps}')
        (d / 'scope.json').write_text(json.dumps(caps) + '\n')
    t0 = time.monotonic(); deadline = t0 + T; fmt = job['fmt']
    if c == 'C1': v = crisp(job, d, 'pdr', None, None, T)
    elif c == 'C2': v = crisp_deepen(job, d, 'kind', 'auto' if fmt == 'aig' else 'word', deadline)
    elif c == 'C3': v = crisp_deepen(job, d, 'bmc', 'bit' if fmt == 'aig' else 'word', deadline)
    elif c == 'R1': v = abc_pdr(job, d, T)
    elif c == 'R2i': v = pono(job, d, 'ic3bits', T)
    elif c == 'R2k': v = pono(job, d, 'ind', T)
    elif c == 'R3': v = btormc(job, d, T)
    elif c == 'R4': v = nuxmv(job, d, T)
    wall = time.monotonic() - t0
    verdict, detail, w = v
    if wall > T: verdict, detail = 'unknown', f'over the {T} s limit ({wall:.1f} s): ' + detail
    killed = oom_kills()
    if killed: verdict, detail, w = 'unknown', 'memory kill: ' + detail, None
    rep = replay(job, d, w) if verdict == 'sat' else 'n/a'
    res = dict(track=job['track'], file=job['file'], category=job['category'], config=c, verdict=verdict,
               wall_s=round(wall, 2), peak_mb=round(peak_bytes() / 2**20), oom_kill=killed,
               witness=str(w) if w else '', replay=rep if verdict == 'sat' else 'n/a', detail=detail[:600])
    if verdict == 'sat' and rep == 'none': res['replay'] = 'uncertified (no AIGER/BTOR2 witness of the original model)'
    res['mem_limit_gib'] = job.get('mem_limit_gib')
    res['ram_gib'] = job.get('ram') if c.startswith('C') else None
    write_result(d, res)


# ---------------------------------------------------------------- orchestration

def file_list(a):
    if a.files:
        rows = list(csv.DictReader(open(a.files), delimiter='\t'))
        return [(r['track'], r['file']) for r in rows]
    out = []
    for t in a.tracks.split(','):
        ext = TRACKS[t]
        out += [(t, str(p.relative_to(Path(a.dataset) / t))) for p in sorted((Path(a.dataset) / t).rglob(f'*.{ext}'))]
    return out


def launch(a, d, mem=None, t_start=None):
    me = str(Path(__file__).resolve())
    mem = mem or (a.retry_mem if (d / 'needs-retry-mem').exists() else a.mem)
    j = json.loads((d / 'job.json').read_text())
    j['ram'] = (a.ram or max(1, mem - 4)) if j['config'].startswith('C') else None
    j['mem_limit_gib'] = mem if a.limiter == 'systemd' else None
    (d / 'job.json').write_text(json.dumps(j, indent=1))
    if a.limiter == 'none':
        cmd = [sys.executable, '-I', me, 'exec', str(d)]
    else:
        cmd = ['systemd-run', '--user', '--wait', '--pipe', '--collect', '--quiet', '-p', f'MemoryMax={mem}G',
               '-p', 'MemorySwapMax=0', '-p', 'LimitCORE=0', '-p', 'OOMPolicy=continue', '-p', 'Nice=10',
               f'--working-directory={d}',
               f"--setenv=PATH={os.environ.get('PATH', '/usr/bin:/bin')}",
               f"--setenv=LD_LIBRARY_PATH={os.environ.get('LD_LIBRARY_PATH', '')}", sys.executable, '-I', me, 'exec', str(d)]
    with open(d / 'service.log', 'w') as log:
        rc = subprocess.run(cmd, stdout=log, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL).returncode
    if not (d / 'result.json').exists():
        detail = (d / 'service.log').read_text(errors='replace')[-300:]
        write_result(d, dict(track=j['track'], file=j['file'], category=j['category'], config=j['config'],
            verdict='unknown', wall_s=None, peak_mb=None, oom_kill=None, witness='', replay='n/a',
            mem_limit_gib=j['mem_limit_gib'], ram_gib=j['ram'], detail=f'worker exit {rc} without result: {detail}'))
    r = json.loads((d / 'result.json').read_text())
    if r['oom_kill'] and a.retry_mem and mem < a.retry_mem:   # one retry with the larger limit
        (d / 'result.json').rename(d / f'result-{mem}G.json'); (d / 'needs-retry-mem').touch()
        if a.max_wall and time.monotonic() - t_start + a.timeout + 60 > a.max_wall: return   # next run starts it
        return launch(a, d, a.retry_mem, t_start)
    print(f"{r['config']:4} {r['verdict']:8} {r['wall_s']!s:>8} s {r['peak_mb']!s:>6} MiB  {r['track']}/{r['file']}"
          f"  {r['replay'] if r['verdict'] == 'sat' else ''}", flush=True)
    return r


def run(a):
    t_start = time.monotonic()
    pub = published(a.published) if a.published else {}
    stop = Event()
    admission = Lock()

    def check(r):
        failures = contradictions([r], pub)
        if r['verdict'] == 'sat' and r['replay'].startswith('fail'):
            failures.append(f"{r['track']}/{r['file']} {r['config']}: {r['replay']}")
        for failure in failures:
            print(f'STOP: {failure}', file=sys.stderr, flush=True)
        if failures:
            stop.set()

    predecessor = results(a.only_unsolved) if a.only_unsolved else []
    if a.only_unsolved and not predecessor:
        raise SystemExit(f'no predecessor results in {a.only_unsolved}')
    for result in results(a.out) + predecessor:
        check(result)
    if stop.is_set():
        return 1

    skip = {(r['track'], r['file']) for r in predecessor if r['verdict'] in ('sat', 'unsat')}
    jobs = []
    for track, f in dict.fromkeys(file_list(a)):
        if (track, f) in skip: continue
        fmt = TRACKS[track]
        model = (Path(a.dataset) / track / f).resolve()
        if not model.is_file(): raise SystemExit(f'model does not exist: {model}')
        for c in a.configs.split(','):
            if fmt not in CONFIGS[c][0]: continue
            d = Path(a.out).resolve() / 'runs' / track / f / c
            job = dict(track=track, file=f, category=str(Path(f).parent), fmt=fmt, config=c, timeout=a.timeout,
                       model=str(model), crisp=a.crisp, bin=a.bin, nuxmv=a.nuxmv, threads=a.threads,
                       scope=a.limiter, requested_mem=a.mem, requested_ram=a.ram, retry_mem=a.retry_mem)
            if (d / 'result.json').exists():
                recorded = json.loads((d / 'job.json').read_text())
                if any(recorded.get(k) != v for k, v in job.items()):
                    raise SystemExit(f'run settings changed for {d}: use a new --out directory')
                continue
            if not a.dry_run:
                d.mkdir(parents=True, exist_ok=True)
                (d / 'job.json').write_text(json.dumps(job, indent=1))
            jobs.append(d)
    print(f'{len(jobs)} jobs to run', flush=True)
    if a.dry_run: return 0

    def guarded(d):
        with admission:
            if stop.is_set() or (a.max_wall and time.monotonic() - t_start + a.timeout + 60 > a.max_wall):
                return
        result = launch(a, d, t_start=t_start)
        if result:
            with admission:
                check(result)
    with ThreadPoolExecutor(a.jobs) as ex:
        list(ex.map(guarded, jobs))
    return int(stop.is_set())


# ---------------------------------------------------------------- report

def published(pdir):
    pub = {}
    for t in TRACKS:
        f = Path(pdir) / f"hwmcc25-{t.replace('/', '-')}.csv"
        for r in csv.DictReader(open(f)):
            e = pub.setdefault((t, r['benchmark']), {})
            e[r['config']] = (r['result'], float(r['time_real']))
    return pub


def results(out):
    return [json.loads(f.read_text()) for f in sorted(Path(out).glob('runs/**/result.json'))]


def contradictions(res, pub):
    bad = []
    for r in res:
        p = {v for v, _ in pub.get((r['track'], r['file']), {}).values()} & {'sat', 'unsat'}
        if r['verdict'] in ('sat', 'unsat') and (p - {r['verdict']}):
            bad.append(f"{r['config']} {r['verdict']} vs published {'/'.join(sorted(p))}: {r['track']}/{r['file']}")
    return bad


def report(a):
    res, pub = results(a.out), published(a.published); T = a.timeout
    bad = contradictions(res, pub)
    rep_fail = [r for r in res if r['verdict'] == 'sat' and r['replay'].startswith('fail')]
    with open(Path(a.out) / 'results.tsv', 'w') as f:
        cols = ['track', 'file', 'category', 'config', 'verdict', 'wall_s', 'peak_mb', 'mem_limit_gib', 'ram_gib', 'oom_kill',
                'replay', 'detail']
        f.write('\t'.join(cols + ['published']) + '\n')
        for r in res:
            p = sorted({v for v, _ in pub.get((r['track'], r['file']), {}).values()} & {'sat', 'unsat'})
            f.write('\t'.join(str(r.get(c, '')).replace('\t', ' ').replace('\n', ' ') for c in cols) + '\t' + '/'.join(p) + '\n')
    lines = [f'# HWMCC\'25 harness report ({T} s per run)', '']
    caps = Counter((r.get('mem_limit_gib'), r.get('ram_gib')) for r in res)   # each row's cap is in results.tsv
    lines += ['Memory: ' + ', '.join(f"{n} runs at {m}G" + (f" (ram {g}G)" if g else ' (no ram)')
                                    for (m, g), n in sorted(caps.items(), key=lambda x: (x[0][0] or 0, x[0][1] or 0))), '']
    gaps = []
    for t in TRACKS:
        rt = [r for r in res if r['track'] == t]
        if not rt: continue
        files = sorted({r['file'] for r in rt})
        cfgs = [c for c in CONFIGS if any(r['config'] == c for r in rt)]
        solved = lambda rs: {r['file'] for r in rs if r['verdict'] in ('sat', 'unsat')}

        def par2(c):
            by = {r['file']: r for r in rt if r['config'] == c}
            s = sum(by[f]['wall_s'] if f in by and by[f]['verdict'] in ('sat', 'unsat') else 2 * T for f in files)
            return s / len(files)

        pt = {f: pub.get((t, f), {}) for f in files}
        tools = sorted({k for e in pt.values() for k in e})
        psolved = lambda tl, lim: {f for f in files if any(pt[f].get(x, ('', 0))[0] in ('sat', 'unsat')
                                                          and pt[f][x][1] <= lim for x in tl)}
        best = max(tools, key=lambda x: (len(psolved([x], T)), -sum(min(pt[f].get(x, ('', 2 * T))[1], 2 * T)
                                                                   if pt[f].get(x, ('',))[0] in ('sat', 'unsat') else 2 * T for f in files)), default=None)
        bestfull = max(tools, key=lambda x: len(psolved([x], 1e9)), default=None)
        lines += [f'## {t} ({len(files)} files)', '', '| configuration | solved | sat | unsat | PAR-2 (s) |', '|---|---:|---:|---:|---:|']
        for c in cfgs:
            rc = [r for r in rt if r['config'] == c]
            lines.append(f"| {c}: {CONFIGS[c][1]} | {len(solved(rc))} | {sum(r['verdict'] == 'sat' for r in rc)} | "
                         f"{sum(r['verdict'] == 'unsat' for r in rc)} | {par2(c):.1f} |")
        uc = solved([r for r in rt if r['config'].startswith('C')]); ur = solved([r for r in rt if r['config'].startswith('R') and r['config'] != 'R4'])
        lines.append(f'| union C (Crisp today) | {len(uc)} | | | |')
        lines.append(f'| union R1-R3 (reference engines; R4 is comparison only) | {len(ur)} | | | |')
        if best:
            lines.append(f'| best single published tool within {T} s ({best}) | {len(psolved([best], T))} | | | |')
            lines.append(f'| best single published tool, HWMCC limit ({bestfull}) | {len(psolved([bestfull], 1e9))} | | | |')
            lines.append(f'| union of published tools within {T} s | {len(psolved(tools, T))} | | | |')
            lines.append(f'| union of published tools, HWMCC limit | {len(psolved(tools, 1e9))} | | | |')
        lines.append('')
        for f in files:
            if f not in uc and (f in solved([r for r in rt if r['config'].startswith('R')]) or f in psolved(tools, 1e9)):
                who = sorted({r['config'] for r in rt if r['file'] == f and r['verdict'] in ('sat', 'unsat')} |
                             {x for x in tools if pt[f][x][0] in ('sat', 'unsat')})
                gaps.append(f"| {t} | {f} | {Path(f).parent} | {'/'.join(sorted({v for v, _ in pt[f].values()} & {'sat', 'unsat'}))} | {', '.join(who)} |")
    sat_rows = [r for r in res if r['verdict'] == 'sat']
    lines += ['## Certification', '',
              f"- contradictions with the published answers: {len(bad)}" + ''.join(f'\n  - {b}' for b in bad),
              f"- sat answers: {len(sat_rows)}; witness replayed and passed: {sum(r['replay'] == 'pass' for r in sat_rows)}; "
              f"replay failed: {len(rep_fail)}; replay tool crashes (uncertified): "
              f"{sum(r['replay'].startswith('replay tool crash:') for r in sat_rows)}; uncertified (no AIGER/BTOR2 witness): "
              f"{sum(r['replay'].startswith('uncertified') for r in sat_rows)}",
              '', '## Gap list (solved by a reference or published tool, by no Crisp configuration)', '',
              '| track | file | category | answer | solved by |', '|---|---|---|---|---|'] + gaps
    (Path(a.out) / 'report.md').write_text('\n'.join(lines) + '\n')
    print('\n'.join(lines))
    sys.exit(1 if bad or rep_fail else 0)


def controls(a):
    """Detect flipped verdicts and require at least one truncated witness to be rejected by replay."""
    res, pub = results(a.out), published(a.published); ok = True
    decided = [r for r in res if r['verdict'] in ('sat', 'unsat')]
    flipped = [dict(r, verdict='unsat' if r['verdict'] == 'sat' else 'sat') for r in decided]
    pubbed = [r for r in flipped if any(v in ('sat', 'unsat') for v, _ in pub.get((r['track'], r['file']), {}).values())]
    n = len(contradictions(pubbed, pub))
    print(f'control 1 (flipped verdicts): {n}/{len(pubbed)} detected as contradictions'); ok &= n == len(pubbed) and n > 0
    replay_controls = 0
    for r in res:
        if r['replay'] != 'pass': continue
        w = Path(r['witness']); lines = w.read_text().splitlines()
        # Witness body: header lines, then one input vector per frame ('@k' blocks in BTOR2), ending in '.'.
        if w.suffix == '.btorwit':
            frames = [i for i, l in enumerate(lines) if l.startswith('@')]
            if len(frames) < 2: print(f'control 2 skipped (1 frame): {w}'); continue
            cut = lines[:frames[-1]] + ['.']
        else:
            body = [i for i, l in enumerate(lines) if l != '.']
            if len(body) < 4: print(f'control 2 skipped (1 frame): {w}'); continue
            cut = lines[:body[-1]] + ['.']
        rowdir = Path(a.out).resolve() / 'runs' / r['track'] / r['file'] / r['config']
        job = json.loads((rowdir / 'job.json').read_text())
        with tempfile.TemporaryDirectory(prefix='cut-witness-', dir=Path(a.out).resolve()) as scratch:
            directory = Path(scratch)
            baseline = replay(job, directory, w.resolve())
            if baseline != 'pass':
                print(f"control 2 (original witness replay incomplete): {r['config']} {r['file']}: {baseline[:100]}")
                continue
            c = directory / w.name
            c.write_text('\n'.join(cut) + '\n')
            v = replay(job, directory, c)
        rejected = v.startswith('fail: rejected ')
        replay_controls += rejected
        outcome = 'rejected' if rejected else 'still valid' if v == 'pass' else 'replay incomplete'
        print(f"control 2 (witness cut before its last frame) {outcome}: {r['config']} {r['file']}: {v[:100]}")
    if replay_controls == 0:
        print('control 2 incomplete: no replay-negative case ran and was rejected', file=sys.stderr)
        ok = False
    sys.exit(0 if ok else 1)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    s = p.add_subparsers(dest='cmd', required=True)
    r = s.add_parser('run')
    r.add_argument('--dataset', required=True); r.add_argument('--out', required=True)
    r.add_argument('--published', help='HWMCC CSV directory; stop launching jobs on any contradiction')
    r.add_argument('--files'); r.add_argument('--tracks', default=','.join(TRACKS))
    r.add_argument('--configs', default='C1,C2,C3,R1,R2i,R2k,R3')
    r.add_argument('--timeout', type=int, default=300); r.add_argument('--jobs', type=int, default=1)
    r.add_argument('--mem', type=int, default=120, help='GiB per job (systemd limiter)')
    r.add_argument('--ram', type=int, default=0, help="Crisp's [resource] ram in GiB (default: the job's --mem less 4)")
    r.add_argument('--threads', type=int, default=1); r.add_argument('--limiter', choices=['systemd', 'none'], default='systemd')
    r.add_argument('--crisp', default='crisp'); r.add_argument('--bin', default='', help='directory of yosys-abc, pono, btormc, aigsim, btorsim')
    r.add_argument('--nuxmv', default='nuXmv'); r.add_argument('--only-unsolved', help='skip files any configuration decided in this earlier --out')
    r.add_argument('--max-wall', type=int, default=0, help='start no job that could end after this many seconds')
    r.add_argument('--retry-mem', type=int, default=0, help='rerun a job killed at the memory limit once with this many GiB')
    r.add_argument('--dry-run', action='store_true', help='only count the jobs left to run')
    for n in ('report', 'controls'):
        q = s.add_parser(n); q.add_argument('--out', required=True); q.add_argument('--published', required=True)
        q.add_argument('--timeout', type=int, default=300)
    e = s.add_parser('exec'); e.add_argument('dir')
    a = p.parse_args()
    if a.cmd == 'exec': exec_job(a.dir)
    elif a.cmd == 'run':
        if a.only_unsolved and not a.published:
            p.error('--only-unsolved requires --published to check predecessor results')
        if min(a.mem, a.timeout, a.threads, a.jobs) < 1 or not 0 <= a.ram <= a.mem:
            p.error('need positive --mem, --timeout, --threads and --jobs, with 0 <= --ram <= --mem')
        names = a.configs.split(',')
        if len(set(names)) != len(names) or any(c not in CONFIGS for c in names):
            p.error('select distinct known configurations with --configs')
        if a.bin: a.bin = str(Path(a.bin).resolve())
        for attr in ('crisp', 'nuxmv'):
            executable = shutil.which(getattr(a, attr))
            if executable: setattr(a, attr, str(Path(executable).resolve()))
        if not a.dry_run:
            required = []
            if any(c.startswith('C') for c in names): required.append(a.crisp)
            if 'R1' in names: required += [tool(vars(a), 'yosys-abc'), tool(vars(a), 'aigunconstraint')]
            if 'R2i' in names or 'R2k' in names: required.append(tool(vars(a), 'pono'))
            if 'R3' in names: required.append(tool(vars(a), 'btormc'))
            if any(c in ('R2i', 'R2k', 'R3') for c in names): required.append(tool(vars(a), 'btorsim'))
            if 'R4' in names: required.append(a.nuxmv)
            for executable in required:
                if not shutil.which(executable): p.error(f'executable not found: {executable}')
        sys.exit(run(a))
    elif a.cmd == 'report': report(a)
    else: controls(a)


if __name__ == '__main__':
    main()
