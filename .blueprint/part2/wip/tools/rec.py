# records: python rec.py SPEC   (SPEC: python file defining PLAN = {heading prefix: new body}, FILL = text, POINTER = text)
import sys,re
R='D:/27621/lean/HarmonicMap/'
ns={}; exec(open(sys.argv[1],encoding='utf-8').read(),ns)
p=R+'PART2_PLAN.md'; s=open(p,encoding='utf-8',newline='').read()
for h,b in ns.get('PLAN',{}).items():
    i=s.index('### '+h); j=s.index('\n',i)+1; k=min(x for x in (s.find('\n### ',j),s.find('\n## ',j)) if x>0)
    s=s[:j]+'\n'+b.strip('\n')+'\n'+s[k:]
for a,b in ns.get('PLANREP',[]):
    assert s.count(a)==1,s.count(a); s=s.replace(a,b)
open(p,'w',encoding='utf-8',newline='').write(s)
HEAD='# Part II, remaining chapters (one paragraph per finished chapter)'
def crlf(f):
    q=R+f; t=open(q,encoding='utf-8',newline='').read(); assert '\r\n' in t; return q,t.replace('\r\n','\n')
def put(q,t): open(q,'w',encoding='utf-8',newline='').write(t.replace('\n','\r\n'))
q,t=crlf('FILL.md')
if ns.get('FILL'):
    if HEAD not in t:
        t=t.replace('## RESUME POINTER',HEAD+'\n\n## RESUME POINTER')
    t=t.replace('## RESUME POINTER',ns['FILL'].strip('\n')+'\n\n## RESUME POINTER')
if ns.get('POINTER'): t=t[:t.index('## RESUME POINTER')]+'## RESUME POINTER\n\n'+ns['POINTER'].strip('\n')+'\n'
put(q,t)
if ns.get('POINTER'):
    q,t=crlf('BLUEPRINT_PROGRESS.md'); t=t[:t.rindex('## RESUME POINTER')]+'## RESUME POINTER\n\n'+ns['POINTER'].strip('\n')+'\n'; put(q,t)
