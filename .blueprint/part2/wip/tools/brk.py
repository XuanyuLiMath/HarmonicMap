# brk.py SPEC : SPEC defines B = {file: [(line start text, break before this text, extra indent)]}; applies to every long line that starts so
import sys
sys.stdout.reconfigure(encoding='utf-8')
L='C:/Users/27621/AppData/Local/Temp/claude/s/058119229284/scratchpad/p2/lib/P2/'
ns={}; exec(open(sys.argv[1],encoding='utf-8').read(),ns)
for f,rs in ns['B'].items():
    s=open(L+f+'.lean',encoding='utf-8').read().split('\n'); out=[]
    for l in s:
        if len(l)>100:
            for a,b,k in rs:
                if l.lstrip().startswith(a) and b in l:
                    i=l.rindex(b); ind=len(l)-len(l.lstrip())
                    out+=[l[:i].rstrip(),' '*(ind+k)+l[i:].lstrip()]; break
            else: out.append(l)
        else: out.append(l)
    for i,l in enumerate(out,1):
        if len(l)>100: print('STILL',f,i,l)
    open(L+f+'.lean','w',encoding='utf-8',newline='\n').write('\n'.join(out))
