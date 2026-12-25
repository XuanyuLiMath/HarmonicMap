# usage: ed.py SPEC ; SPEC python file defining E = {file: [(old,new),...]} relative to lib/P2 or absolute
import sys
P='C:/Users/27621/AppData/Local/Temp/claude/s/058119229284/scratchpad/p2/lib/P2/'
ns={}; exec(open(sys.argv[1],encoding='utf-8').read(),ns)
for f,L in ns['E'].items():
    p=f if ':' in f else P+f+'.lean'
    s=open(p,encoding='utf-8',newline='').read(); crlf='\r\n' in s; s=s.replace('\r\n','\n')
    for a,b in L:
        if s.count(a)!=1: print('COUNT',s.count(a),f,a[:60].encode('ascii','replace')); sys.exit(1)
        s=s.replace(a,b)
    open(p,'w',encoding='utf-8',newline='').write(s.replace('\n','\r\n') if crlf else s)
    for i,l in enumerate(s.split('\n')):
        if len(l)>100: print('LONG',f,i+1)
