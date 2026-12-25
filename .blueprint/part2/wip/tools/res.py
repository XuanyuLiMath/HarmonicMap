import json,sys
sys.stdout.reconfigure(encoding='utf-8')
for l in open(sys.argv[1],encoding='utf-8'):
    o=json.loads(l)
    if o.get('type')=='result' and isinstance(o.get('result'),dict):
        r=o['result']; print('#####',o.get('agentId'),r.get('status'))
        for f in r.get('files',[]):
            if isinstance(f,dict): print('  ',f['module'],'->',f['finalPath'],'|',', '.join(x[:60] for x in f['mainTheorems'])[:260])
        if len(sys.argv)>2: print(r.get('notes','')[:int(sys.argv[2])])
