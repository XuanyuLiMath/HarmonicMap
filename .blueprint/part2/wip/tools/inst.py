# inst.py NAME... : copy finished P2 modules to their final places (imports rewritten) and add them to HarmonicMap.lean
import json,re,sys,os
sys.stdout.reconfigure(encoding='utf-8')
B='C:/Users/27621/AppData/Local/Temp/claude/s/058119229284/scratchpad/p2/'; L=B+'lib/P2/'; R='D:/27621/lean/HarmonicMap/'
F=json.load(open(B+'py/fin.json')); 
agg=open(R+'HarmonicMap.lean',encoding='utf-8').read().split('\n')
done=[]
for n in sys.argv[1:]:
    s=open(L+n+'.lean',encoding='utf-8').read()
    assert 'sorry' not in s,n
    def imp(m):
        x=m.group(1); assert x in F,(n,x); return 'public import HarmonicMap.'+F[x].replace('/','.')
    s=re.sub(r'public import P2\.(\w+)',imp,s)
    assert 'P2.' not in s,(n,[l for l in s.split('\n') if 'P2.' in l])
    # no duplicated imports
    out=[];seen=set()
    for l in s.split('\n'):
        if l.startswith('public import'):
            if l in seen: continue
            seen.add(l)
        out.append(l)
    s='\n'.join(out)
    assert all(len(l)<=100 for l in out),(n,[i+1 for i,l in enumerate(out) if len(l)>100])
    p=R+'HarmonicMap/'+F[n]+'.lean'
    open(p,'w',encoding='utf-8',newline='\n').write(s)
    mod='import HarmonicMap.'+F[n].replace('/','.')
    if mod not in agg: done.append(mod)
if done:
    # insert before the first aggregate line that is a SixSphere chapter file, keep the order given
    i=agg.index('import HarmonicMap.SixSphere.DegreeCoupling')
    agg[i:i]=done
    open(R+'HarmonicMap.lean','w',encoding='utf-8',newline='\n').write('\n'.join(agg))
print('installed',len(sys.argv)-1,'new in aggregate',len(done))
