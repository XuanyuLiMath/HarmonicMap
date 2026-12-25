# shw.py : reads compiler output on stdin; `show` -> `change` where reported; inserts reported missing spaces
import re,sys
sys.stdin.reconfigure(encoding='utf-8'); sys.stdout.reconfigure(encoding='utf-8')
L='C:/Users/27621/AppData/Local/Temp/claude/s/058119229284/scratchpad/p2/lib/P2/'
t=sys.stdin.read(); d={}; sp={}
for m in re.finditer(r'(\w+)\.lean:(\d+):(\d+): warning: The `show` tactic',t): d.setdefault(m.group(1),[]).append((int(m.group(2)),int(m.group(3))))
for m in re.finditer(r"(\w+)\.lean:(\d+):(\d+): warning: missing space in the source\n+This part of the code\n+  '(.*)'\nshould be written as\n+  '(.*)'",t):
    sp.setdefault(m.group(1),[]).append((int(m.group(2)),m.group(5)))
for f in set(d)|set(sp):
    s=open(L+f+'.lean',encoding='utf-8').read().split('\n'); n=0
    for a,b in sorted(set(d.get(f,[])),reverse=True):
        if s[a-1][b:b+5]=='show ': s[a-1]=s[a-1][:b]+'change '+s[a-1][b+5:]; n+=1
    for a,w in sp.get(f,[]):
        c=w.replace(' ','')
        if c in s[a-1]: s[a-1]=s[a-1].replace(c,w); n+=1
        else: print('?',f,a,c)
    open(L+f+'.lean','w',encoding='utf-8',newline='\n').write('\n'.join(s)); print('fixed',f,n)
