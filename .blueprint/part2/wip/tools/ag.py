import sys,glob,json,os,time
sys.stdout.reconfigure(encoding='utf-8')
n=int(sys.argv[2]) if len(sys.argv)>2 else 1
for f in sorted(glob.glob(sys.argv[1]+'/agent*.jsonl')):
    L=open(f,encoding='utf-8').read().splitlines()
    first=''
    for l in L[:3]:
        o=json.loads(l); c=o.get('message',{}).get('content')
        t=c if isinstance(c,str) else ' '.join(str(b.get('text','')) for b in c if isinstance(b,dict)) if isinstance(c,list) else ''
        for k in ('plan name: ','scratch folder: '):
            if k in t: first=t[t.index(k):][:60].replace('\n',' '); break
        if first: break
    print(os.path.basename(f)[:14],len(L),time.strftime('%H:%M:%S',time.localtime(os.path.getmtime(f))),first)
    k=0
    for l in reversed(L):
        o=json.loads(l); c=o.get('message',{}).get('content')
        if o.get('type') in('assistant','user') and isinstance(c,list):
            for b in c:
                t=str(b.get('text') or b.get('input') or b.get('content') or '')
                if t: print('    ',o.get('type'),b.get('type'),t[:220].replace('\n',' '))
            k+=1
            if k>=n: break
