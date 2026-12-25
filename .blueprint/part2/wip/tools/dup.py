# duplicate public declaration names between modules of the repository (and, with arguments, the scratch modules named)
import re,glob,sys,json,collections
sys.stdout.reconfigure(encoding='utf-8')
R='D:/27621/lean/HarmonicMap/HarmonicMap/'; L='C:/Users/27621/AppData/Local/Temp/claude/s/058119229284/scratchpad/p2/lib/P2/'
D=collections.defaultdict(set)
fs=[(f.replace('\\','/')[len(R):],f) for f in glob.glob(R+'**/*.lean',recursive=True)]+[('P2/'+n,L+n+'.lean') for n in sys.argv[1:]]
for n,f in fs:
    ns=[]
    for l in open(f,encoding='utf-8'):
        if len(l.rstrip('\n'))>100 and n.startswith('P2') is False: print('LONG',n,l.rstrip())
        m=re.match(r'^namespace (\S+)',l)
        if m: ns.append(('n',m.group(1)))
        m=re.match(r'^section\s*(\S*)',l)
        if m: ns.append(('s',m.group(1)))
        if re.match(r'^end\b',l) and ns: ns.pop()
        m=re.match(r'^(?:@\[[^\]]*\]\s*)?(?:noncomputable )?(?:theorem|lemma|def|structure|abbrev|class|instance) (\S+)',l)
        if m: D['.'.join([x for t,x in ns if t=='n']+[m.group(1)])].add(n)
for k,v in D.items():
    if len(v)>1: print(k,sorted(v))
