import pathlib,sys,re,json,hashlib
# Always compare names, not just the length of the printout.
expected=re.findall(r'^#print axioms ([\w.]+)\s*$',pathlib.Path(sys.argv[1]).read_text(),re.M)
contract=pathlib.Path(__file__).with_name('expected.json').read_bytes()
if hashlib.sha256(contract).hexdigest()!='c6ac34d355a550d97746203b9ea5a43644984d0f55d82a055e1baa525c729381': raise SystemExit('audit name contract changed')
if expected!=json.loads(contract)[pathlib.Path(sys.argv[1]).stem]: raise SystemExit('missing or reordered audit command')
actual=pathlib.Path(sys.argv[2]).read_text()
rows=re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]",actual)
allowed={'propext','Classical.choice','Quot.sound'}
if not expected or len(set(expected))!=len(expected) or [n for n,_ in rows]!=expected:raise SystemExit('axiom evidence missing or mismatched: '+repr((expected,rows)))
for n,v in rows:
 if not {x.strip() for x in v.split(',')} <= allowed:raise SystemExit('nonstandard axiom: '+n+' '+v)
if re.search(r'\b(sorryAx|sorry|admit|panic|error:)\b',actual):raise SystemExit('unexpected diagnostic')
print('PASS',sys.argv[1],len(rows),'exact named axiom lists')
