#!/usr/bin/env python3
"""Check the complete note using a source replay of the upstream closure.

Pass the objects directory from verify.py --stage full. A sealed object tree
from the recorded run is also accepted. No downloaded objects are supplied.
"""
from pathlib import Path
import argparse, concurrent.futures as cf, datetime, graphlib, hashlib, json, os, re, subprocess, sys
BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE))
import verify as v
LOCK = '7782edbba3385fa8d5962e2790b7654e236a921ef24d84a945092a8701e6afe5'
PARTS = ('.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig')
ROW = re.compile(r"^'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]$", re.M)
ALLOWED = {'propext','Classical.choice','Quot.sound'}


def need(test, reason):
    if not test: raise RuntimeError(reason)


def pack(value):
    return (json.dumps(value,sort_keys=True,indent=2)+'\n').encode()


def digest(value):
    return hashlib.sha256(pack(value)).hexdigest()


def load(p):
    return json.loads(p.read_bytes())


def inputs():
    lock = BASE/'tools/release.json'
    need(v.sha(lock)==LOCK, 'release contract changed')
    contract = load(lock)
    found = {str(p.relative_to(BASE)) for p in BASE.rglob('*.lean')}
    need(found=={p for p in contract['sources'] if p.endswith('.lean')}, 'Lean inventory changed')
    for rel, expected in contract['sources'].items():
        p = BASE/rel
        need(p.resolve()==p and v.sha(p)==expected, 'changed input: '+rel)
    for name, rows in contract['audits'].items():
        path = (BASE/v.module(name)).with_suffix('.lean')
        ordered = re.findall(r'^#print axioms ([\w.]+)\s*$',path.read_text(),re.M)
        need(ordered==[n for n,_ in rows], 'audit commands changed: '+name)
    return contract


def check_rows(text, expected):
    rows = [[key,[x.strip() for x in value.split(',')]] for key,value in ROW.findall(text)]
    need(text.count('depends on axioms:')==len(rows) and 'does not depend on any axioms' not in text, 'unparsed row')
    need(rows==expected, 'wrong number, order, name or axiom list: '+repr(rows)[:240])
    need(all(set(ax)<=ALLOWED for _,ax in rows), 'unexpected axiom')
    need(not re.search(r'\b(sorryAx|sorry|admit|panic)\b|error:|warning:',text), 'diagnostic in output')
    return rows


def upstream_objects(root, graph, contract):
    """All published object parts or a locally generated full-run manifest."""
    want = {n.replace('.','/')+e for n in graph for e in PARTS}
    hits = {str(p.relative_to(root)) for p in (root/'OAI').rglob('*') if p.is_file() and p.name.endswith(PARTS)}
    need(hits==want, 'incomplete or extra upstream object set')
    values = {}
    for name in sorted(want):
        p = root/name
        need(p==p.resolve() and p.stat().st_size>0, 'bad object: '+name)
        values[name] = v.sha(p)
    key = digest(values)
    if key==contract['sealed_oai_objects']:
        return key,'sealed source-replay objects'
    run = root.parent
    need(root.name=='objects', 'use the objects directory from verify.py --stage full')
    receipt = load(run/'receipt.json')
    need(receipt['stage']=='full' and receipt['checked']==len(graph) and receipt['lean']==v.LEAN
         and receipt['mathlib']==v.MATHLIB and receipt['oai']==v.OAI and receipt['source_manifest']==v.SOURCE,
         'wrong upstream replay')
    need(v.sha(run/'objects.sha256')==receipt['records']['objects.sha256'], 'wrong full-run manifest')
    recorded = {}
    for line in (run/'objects.sha256').read_text().splitlines():
        sha, path = line.split('  ',1)
        if path.startswith('objects/OAI/') and path.endswith(PARTS):
            recorded[path[len('objects/'):]]=sha
    need(values==recorded,'objects changed since the local source replay')
    return key,'external verify.py full run (authenticate separately)'


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for k in ('upstream','mathlib','objects','out'):
        cli.add_argument('--'+k,type=Path,required=True)
    cli.add_argument('--jobs',type=int,default=2)
    cfg = cli.parse_args(); need(1<=cfg.jobs<=16,'jobs must be 1..16')
    src, ml, cache, out = [p.resolve() for p in (cfg.upstream,cfg.mathlib,cfg.objects,cfg.out)]
    need(all(os.pathsep not in str(p) for p in (src,ml,cache,out,BASE)), 'bad path')
    need(all(p!=out and p not in out.parents for p in (src,ml,cache,BASE)), 'choose a separate output directory')
    contract = inputs(); script = v.sha(Path(__file__).resolve()); ext = {}
    graph = v.check_source(src,ext); lean,libs,trust = v.external(ml,BASE,v.MATHLIB,v.LEAN)
    checker = lean.with_name('leanchecker'); trust_checker = v.sha(checker)
    files = {'.'.join(Path(p).with_suffix('').parts):Path(p) for p in contract['sources'] if p.endswith('.lean')}
    imports = {d for n in graph for d in ext[n]}; deps = {}; upstream = {}
    for n,p in files.items():
        ds = v.IMPORT.findall((BASE/p).read_text()); deps[n] = [d for d in ds if d in files]
        upstream[n] = [d for d in ds if d in graph]
        for d in ds:
            if d in files or d in graph: continue
            need(d.startswith(('Mathlib.','Lean.','Std.')), 'unresolved import: '+d); imports.add(d)
    # Do not let pre-existing local objects enter the build. Only an OAI
    # subtree is copied into the search path via a private directory link.
    out.mkdir(parents=True,exist_ok=False); obj=out/'objects';obj.mkdir(); logs=out/'logs';logs.mkdir()
    dep=out/'upstream';dep.mkdir();(dep/'OAI').symlink_to(cache/'OAI',target_is_directory=True)
    def seal():
        need((dep/'OAI').resolve()==cache/'OAI' and set(dep.iterdir())=={dep/'OAI'},'upstream path changed')
        return upstream_objects(cache,graph,contract)
    external = v.object_lock(imports,libs,lean); key, provenance = seal()
    print('Upstream:',provenance, key, 'direct external objects:',len(external),flush=True)
    env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[obj,dep,*libs])),LEAN_NUM_THREADS='2')
    env.pop('LEAN_SRC_PATH',None)
    def compile_one(n):
        p=files[n]; target=(obj/p).with_suffix('.olean'); target.parent.mkdir(exist_ok=True,parents=True)
        log=logs/(n+'.log'); cmd=[str(lean),'-j2','-DwarningAsError=true','-o',str(target),str(p)]
        with log.open('wb') as f:
            subprocess.run(cmd,cwd=BASE,env=env,stdout=f,stderr=subprocess.STDOUT,check=True)
        need(target.is_file() and target.stat().st_size>0,'missing '+n)
        check_rows(log.read_text(),contract['audits'].get(n,[]))
        if n in load(BASE/'tools/expected.json'):
            subprocess.run([sys.executable,'-IBS','tools/axiom_check.py',str(p),str(log)],cwd=BASE,check=True)
        print('Compiled',n,flush=True)
    def replay(n):
        log=logs/(n+'.replay')
        with log.open('wb') as f:
            subprocess.run([str(checker),'--verbose',n],cwd=BASE,env=env,stdout=f,stderr=subprocess.STDOUT,check=True)
        need(log.read_text().strip()=='replaying '+n, 'unexpected replay output: '+n)
        print('Replayed',n,flush=True)
    def built():
        return {str(p.relative_to(obj)):v.sha(p) for p in sorted(obj.rglob('*')) if p.is_file()}
    ts=graphlib.TopologicalSorter(deps);ts.prepare();ready=[];busy={}
    with cf.ThreadPoolExecutor(cfg.jobs) as pool:
        while ts.is_active():
            ready.extend(ts.get_ready())
            while ready and len(busy)<cfg.jobs:
                n=ready.pop(); busy[pool.submit(compile_one,n)]=n
            for task in cf.wait(busy,return_when=cf.FIRST_COMPLETED).done:
                task.result(); ts.done(busy.pop(task))
        state=built(); list(pool.map(replay,sorted(files)))
    need(inputs()==contract and script==v.sha(Path(__file__).resolve()), 'project changed')
    need(v.check_source(src,{})==graph and seal()==(key,provenance),'upstream changed')
    need(v.external(ml,BASE,v.MATHLIB,v.LEAN)==(lean,libs,trust) and v.sha(checker)==trust_checker,'toolchain changed')
    need(v.object_lock(imports,libs,lean)==external and state==built(),'object changed')
    rows={n:check_rows((logs/(n+'.log')).read_text(),xs) for n,xs in contract['audits'].items()}
    for n in files:
        need((logs/(n+'.replay')).read_text().strip()=='replaying '+n,'missing replay: '+n)
    names={k for rs in rows.values() for k,_ in rs}; total=sum(map(len,rows.values()))
    need((len(files),len(rows),total,len(names))==(48,19,156,139),'incomplete')
    report=dict(result='PASS',kind='strict local rebuild and targeted kernel replay, using replayed upstream objects',
        checked_at=datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds'),jobs=cfg.jobs,
        contract_sha256=LOCK,checker_script_sha256=script,leanchecker_sha256=trust_checker,
        upstream=dict(revision=v.OAI,modules=len(graph),source_manifest=v.SOURCE,object_digest=key,origin=provenance),
        mathlib=v.MATHLIB,environment=trust,direct_external_objects=len(external),external_digest=digest(external),
        compiled=sorted(files),replayed=sorted(files),local_object_digest=digest(state),
        logs={p.name:v.sha(p) for p in sorted(logs.iterdir())},audit_groups=len(rows),named_rows=total,
        distinct_names=len(names),axioms=sorted({a for r in rows.values() for _,xs in r for a in xs}),
        boundary='Prebuilt toolchain, mathlib and its dependencies are trusted. No independent conductor or local epsilon formula.')
    (out/'report.json').write_bytes(pack(report))
    print('PASS:',len(files),'strict builds and targeted replays;',total,'axiom rows;',len(names),'distinct names')


if __name__=='__main__': main()
