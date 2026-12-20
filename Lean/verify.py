#!/usr/bin/env python3
"""Offline source replay. Never uses OAI .oleans from a supplied checkout."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
from tools.environment import external, object_lock, file_lock, sha
import argparse, hashlib, json, os, re, subprocess, sys, time

BASE = Path(__file__).resolve().parent
LEAN = '5045d0056413266e57c625dcd7c365b10e377c52'
MATHLIB = 'd13f23b723b8a846827a245b89c10fc7d3f11612'
OAI = '25d68c071b4859f800ddbe07a3d51f37830104d2'
SOURCE = 'c3f23ea491f8c4201a7e5459eb07fb39fa1f6c24079a05842aeb90330d4ec467'
RAD = 'OAI.NumberTheory.BSD.RADCOM'
RC = 'OAI.NumberTheory.RankCircuits.'
MOD = [RC+'LT.Coda', RC+'XL.Modularity']
BR = ['OAI.NumberTheory.BSD.Statement', RC+'Arithmetic']
ROOTS = {'bridge': BR, 'analytic': MOD, 'full': [RAD]}
IMPORT = re.compile(r"^\s*(?:(?:public|private|meta|all)\s+)*import\s+(?:all\s+)?([\w.\u00AB\u00BB\-']+)", re.M)

def need(ok, msg):
    if not ok: raise SystemExit(msg)

def module(name): return Path(*name.split('.'))
def hashbytes(x): return hashlib.sha256(x).hexdigest()
def git(path,*args):
    return subprocess.check_output(['git','-C',str(path),*args],text=True).strip()

def check_source(src,external_deps):
    # Compare one digest covering every selected filename and its actual bytes.
    files = {x:hashbytes((src/x).read_bytes()) for x in
             ['lean-toolchain','lakefile.lean','lake-manifest.json','LICENSE']}
    g = {}; todo = [RAD]
    while todo:
        n = todo.pop()
        if n in g: continue
        path = module(n).with_suffix('.lean').as_posix()
        data = (src/path).read_bytes(); files[path] = hashbytes(data)
        body = re.sub(r'/-.*?-/|--[^\n]*','',data.decode(),flags=re.S)
        deps = list(dict.fromkeys(IMPORT.findall(body)))
        need(all(d.split('.')[0] in ('OAI','Mathlib','Lean','Std','Init','Batteries','Qq','Aesop') for d in deps),
             f'Unexpected dependency of {n}: {deps}')
        external_deps[n] = [d for d in deps if not d.startswith("OAI.")]
        g[n] = [d for d in deps if d.startswith('OAI.')]; todo.extend(g[n])
    manifest = ''.join(files[k]+'  src/'+k+'\n' for k in sorted(files))
    need(len(g)==14599 and hashbytes(manifest.encode())==SOURCE,'Upstream source lock mismatch')
    print('Pinned OAI sources:',len(g),SOURCE,flush=True)
    return g

def closure(g,roots):
    seen = {}; todo = list(roots)
    while todo:
        n = todo.pop()
        if n not in seen: seen[n] = g[n]; todo.extend(g[n])
    return seen

def main():
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument('--upstream',type=Path,required=True,help='openai/math/lean directory, not its parent')
    a.add_argument('--mathlib',type=Path,required=True,help='pinned mathlib4 clone with compiled dependencies')
    a.add_argument('--stage',choices=ROOTS,default='full')
    a.add_argument('--jobs',type=int,default=2,help='simultaneous modules; each uses two Lean workers')
    a.add_argument('--out',type=Path,help='new scratch path, must not exist')
    a.add_argument('--plan',action='store_true',help='check the source lock and print the build size only')
    a.add_argument('--preflight',action='store_true',help='check external dependencies and test imports; no proof')
    cfg = a.parse_args(); ml = cfg.mathlib.resolve(); src = cfg.upstream.resolve()
    need(1<=cfg.jobs<=48,'jobs must be 1..48')
    need(not(cfg.plan and cfg.preflight),'Choose one inspection mode')
    before = file_lock(BASE); edges = {}
    g = closure(check_source(src,edges),ROOTS[cfg.stage]); list(TopologicalSorter(g).static_order())
    print('Stage:',cfg.stage,'upstream modules:',len(g),flush=True)
    if cfg.plan: print('SOURCE_PLAN_ONLY: no proof was compiled');return
    lean,paths,trust = external(ml,BASE,MATHLIB,LEAN)
    imports = {d for n in g for d in edges[n]}
    for path in [*BASE.glob('Parity/*.lean'), *BASE.glob('*.lean')]:
        imports.update(n for n in IMPORT.findall(path.read_text()) if n.startswith(('Mathlib.','Lean.','Std.')))
    objects = object_lock(imports,paths,lean)
    env = os.environ.copy();env.update(LEAN_PATH=os.pathsep.join(map(str,paths)),LEAN_NUM_THREADS='2')
    env.pop('LEAN_SRC_PATH',None)
    if cfg.preflight:
        subprocess.run([str(lean),'-j2','--stdin'],env=env,cwd=BASE,check=True,text=True,
            input='import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction\nimport Mathlib.Analysis.Analytic.Order\n#check analyticOrderAt\n')
        print('PREFLIGHT_ONLY: checked',len(objects),'external import objects; not a proof'); return
    need(cfg.out is not None,'Supply a new --out directory')
    out=cfg.out.resolve(); need(os.pathsep not in str(out) and all(out!=q and q not in out.parents for q in [src,BASE,ml]),'Unsafe output location')
    out.mkdir(parents=True,exist_ok=False); obj=out/'objects';obj.mkdir();logs=out/'logs';logs.mkdir()
    env['LEAN_PATH']=os.pathsep.join(map(str,[obj,*paths]))
    commands={}
    (out/'dag.json').write_text(json.dumps(g,sort_keys=True)+'\n')
    (out/'external.json').write_text(json.dumps(objects,sort_keys=True)+'\n')
    def compile_one(n,upstream=True,audit=False):
        rel = module(n); cwd = src if upstream else BASE; target = (obj/rel).with_suffix('.olean')
        log = logs/(n+'.log'); target.parent.mkdir(parents=True,exist_ok=True)
        options = ['-DautoImplicit=false'] if upstream else ['-DwarningAsError=true']
        if n==RAD or n.startswith(RAD+'.'):
            options += ['-Dbackward.isDefEq.respectTransparency=false',
                        '-Dbackward.inferInstanceAs.wrap.reuseSubInstances=false']
        cmd = [str(lean),'-j2',*options]
        if not audit: cmd += ['-o',str(target)]
        cmd.append(str(rel)+'.lean')
        commands[n]=cmd
        with log.open('wb') as f:
            p = subprocess.run(cmd,env=env,cwd=cwd,stdout=f,stderr=subprocess.STDOUT)
        if p.returncode or (not audit and (not target.is_file() or not target.stat().st_size)):
            raise RuntimeError('Lean failed, see '+str(log))
        if audit:
            subprocess.run([sys.executable,str(BASE/'tools/axiom_check.py'),n+'.lean',str(log)],
                           cwd=BASE,check=True)
    sort = TopologicalSorter(g); sort.prepare(); ready = []; busy = {}; count = 0
    with ThreadPoolExecutor(cfg.jobs) as workers:
        while sort.is_active():
            ready.extend(sort.get_ready())
            while ready and len(busy)<cfg.jobs:
                n = ready.pop(); busy[workers.submit(compile_one,n)] = n
            for job in wait(busy,return_when=FIRST_COMPLETED).done:
                job.result(); sort.done(busy.pop(job)); count+=1
                if count%100==0 or count==len(g): print('Checked',count,'of',len(g),flush=True)
    mods = ['Parity.Reflection','Parity.Completion','Parity.Sign']; audits = []
    if cfg.stage!='bridge':
        mods += ['Parity.Scale','Parity.Nonzero','Parity.Rigidity','Parity.Modular','Parity.Analytic','Canonical','CompletionPack']
        audits += ['AnalyticAudit','CanonicalAudit','PackAudit']
    if cfg.stage!='analytic': mods.append('Parity.EulerBridge'); audits.append('BridgeAudit')
    if cfg.stage=='full': mods += ['Parity.Full','Parity.Certificate','CompletionFinal']; audits += ['FinalAudit','ExactAudit','JointAudit']
    for n in mods: compile_one(n,False)
    for n in audits: compile_one(n,False,True)
    label = {'bridge':'CONDITIONAL IMPLICATION ONLY','analytic':'ANALYTIC THEOREMS ONLY',
             'full':'FULL LEAN ENDPOINTS: REVIEW SOURCE AND STATEMENTS BEFORE PUBLICATION'}[cfg.stage]
    need(before==file_lock(BASE),'Local inputs changed')
    need(closure(check_source(src,{}),ROOTS[cfg.stage])==g,'Source changed')
    need(external(ml,BASE,MATHLIB,LEAN)==(lean,paths,trust) and objects==object_lock(imports,paths,lean),'Dependencies changed')
    (out/'commands.json').write_text(json.dumps(commands,sort_keys=True)+'\n')
    with (out/'objects.sha256').open('w') as fh:
        for path in sorted(obj.rglob('*')):
            if path.is_file(): print(sha(path),'',path.relative_to(out),file=fh)
    with (out/'logs.sha256').open('w') as fh:
        for path in sorted(logs.glob('*.log')): print(sha(path),'',path.relative_to(out),file=fh)
    receipt = dict(environment=trust, records={n:sha(out/n) for n in ('dag.json','commands.json','external.json','objects.sha256','logs.sha256')},stage=cfg.stage,result=label,checked=count,modules=mods,audits=audits,
                   lean=LEAN,mathlib=MATHLIB,oai=OAI,source_manifest=SOURCE,jobs=cfg.jobs,
                   files=before,
                   evidence={n:hashbytes((logs/(n+'.log')).read_bytes()) for n in audits})
    (out/'receipt.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
    print('PASS:',label,flush=True)
if __name__=='__main__': main()
