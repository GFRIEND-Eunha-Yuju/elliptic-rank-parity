"""Check pinned sources and resolve trusted external binaries. Never downloads packages."""
from pathlib import Path
import hashlib, json, os, platform, re, subprocess

def ensure(b,msg):
    if not b: raise SystemExit(msg)

def sha(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1<<20),b''): h.update(b)
    return h.hexdigest()

def file_lock(base):
    paths=[*base.glob('*.lean'),*base.glob('Parity/*.lean'),base/'lean-toolchain',base/'verify.py',
           base/'tools/environment.py',base/'tools/expected.json',base/'tools/axiom_check.py']
    contract=json.loads((base/'tools/expected.json').read_bytes())
    for name,required in contract.items():
        actual=re.findall(r'^#print axioms ([\w.]+)\s*$',(base/(name+'.lean')).read_text(),re.M)
        ensure(actual==required,'audit command mismatch: '+name)
    for p in paths: ensure(p.resolve()==p,'refusing symlink in local inputs: '+p.name)
    return {str(p.relative_to(base)):sha(p) for p in paths}

def get(cmd,where):
    return subprocess.check_output(cmd,cwd=where,text=True).strip()

def clean(path,rev,scope=()):
    ensure(get(['git','rev-parse','HEAD'],path)==rev,'wrong Git revision: '+path.name)
    subprocess.run(['git','diff','--quiet','HEAD','--',*scope],cwd=path,check=True)

def external(ml,base,rev,lean_rev):
    clean(ml,rev,['Mathlib','Mathlib.lean','lake-manifest.json','lakefile.lean','lean-toolchain'])
    sysroot=Path(get(['lean','--print-prefix'],base)).resolve()
    lean=(sysroot/'bin/lean').resolve(strict=True)
    version=get([str(lean),'--version'],base)
    ensure(lean_rev in version,'unexpected Lean installation')
    deps=ml/'.lake/packages'
    pinned={q['name']:q['rev'] for q in json.loads((ml/'lake-manifest.json').read_bytes())['packages']}
    ensure(set(x.name for x in deps.iterdir() if x.is_dir())==set(pinned),'missing or unlisted Lake package')
    paths=[ml/'.lake/build/lib/lean']
    for name in sorted(pinned):
        p=deps/name; clean(p,pinned[name]); d=p/'.lake/build/lib/lean'
        if d.is_dir(): paths.append(d)
    roots={}
    for lib in paths:
        ensure(lib.is_dir() and lib.resolve()==lib and os.pathsep not in str(lib),'bad external library path')
        for x in lib.iterdir():
            if not x.is_dir() and x.suffix!='.olean':continue
            k=x.name if x.is_dir() else x.stem
            ensure(k not in {'OAI','Parity','Canonical','Lean','Init','Std'} and roots.setdefault(k,lib)==lib,
                   'duplicate or forbidden library: '+k)
    ensure(roots.get('Mathlib')==paths[0],'Mathlib not in its own object root')
    return lean,paths,dict(trust='trusted_prebuilt_dependencies',lean_version=version,lean_binary_sha256=sha(lean),
        package_commits=pinned,mathlib_manifest_sha256=sha(ml/'lake-manifest.json'),
        git=get(['git','--version'],base),python=platform.python_version())

def object_lock(imports,paths,lean):
    result={}
    for n in sorted(imports):
        rel=Path(*n.split('.')).with_suffix('.olean')
        hits=[d/rel for d in [*paths,lean.parent.parent/'lib/lean'] if (d/rel).is_file()]
        ensure(len(hits)==1 and hits[0]==hits[0].resolve() and hits[0].stat().st_size>0,
               'missing, aliased or shadowed object: '+n)
        result[n]=sha(hits[0])
    return result
