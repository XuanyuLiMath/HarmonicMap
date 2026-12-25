# clean.py NAME... : remove planning labels from comments, wrap long comment lines; prints what is left
import re,sys,textwrap
sys.stdout.reconfigure(encoding='utf-8')
L='C:/Users/27621/AppData/Local/Temp/claude/s/058119229284/scratchpad/p2/lib/P2/'
LB=r'[A-Z]{1,2}\d{1,2}[a-z]?'
def cap(m): return m.group(1)+m.group(2).upper()
for n in sys.argv[1:]:
    s=open(L+n+'.lean',encoding='utf-8').read()
    s=s.rstrip()+'\n'
    s=re.sub(r'/-! ### '+LB+r'(?:[,–-] ?'+LB+r')* -/\n\n?','',s)
    s=re.sub(r'(/-! ### )'+LB+r'(?:[,–-] ?'+LB+r')*(?: \([^)]*\))?: (\w)',cap,s)
    s=re.sub(r'(/-! ### )'+LB+r'(?:, '+LB+r')+ \(([^)]*)\) -/',lambda m:m.group(1)+m.group(2)[0].upper()+m.group(2)[1:]+' -/',s)
    s=re.sub(r'(/-- )\*\*'+LB+r'\.?\*\*(?: \(II\.[^)]*\))?[:.,]? *([a-zA-Z])',cap,s)
    s=re.sub(r'(/-- )\*\*'+LB+r'\*\* (\(`main)',r'\1\2',s)
    s=re.sub(r'(/-- )'+LB+r'\. +([a-zA-Z])',cap,s)
    s=re.sub(r'(/-- )[A-Z]\d+[a-z]? \(([^)]*)\): ',lambda m:m.group(1)+m.group(2)[0].upper()+m.group(2)[1:]+': ',s)
    s=re.sub(r'(/-- )[A-Z]\d+[a-z]?: (\w)',cap,s)
    s=re.sub(r', group [A-Z]\)',')',s)
    s=re.sub(r'(# .*?), block [A-Z]: ',r'\1: ',s)
    s=re.sub(r'^(\s*-- )(?:Step |step )?(?:[A-Z]|[a-z])?\d: (\w)',r'\1\2',s,flags=re.M)
    s=re.sub(r'(/-! ### )[A-Z]\d+[a-z]? : (\w)',cap,s)
    s=re.sub(r'(/-- )\*\*[A-Z]\d+[a-z]? ?\([^)]*\)\.?\*\* +(\w)',cap,s)
    s=re.sub(r'(/-- )\*\*[A-Z]\d+[a-z]?(?: ?\([^)]*\))?\.?\*\* +',r'\1',s)
    s=re.sub(r' \((?:Groups?|groups?|block|Block) [^)]*\)','',s)
    s=re.sub(r'^(\s*-- )[A-Z]\d ?[:,] ',r'\1',s,flags=re.M)
    # labels in brackets inside comments only
    def com(m):
        t=m.group(0)
        t=re.sub(r' {1,2}\((?:part of )?'+LB+r'(?:[,–-] ?'+LB+r')*\)',' ' if False else '',t)
        t=re.sub(r' \(Group [A-Z]\)','',t)
        return t
    s=re.sub(r'/-[-!].*?-/',com,s,flags=re.S)
    # wrap docstrings that contain long lines
    def wrap(m):
        t=m.group(0)
        if all(len(l)<=100 for l in t.split('\n')) or t.startswith('/-!'): return t
        body=' '.join(t[3:-2].split())
        return '\n'.join(textwrap.wrap('/-- '+body+' -/',100,break_long_words=False,break_on_hyphens=False))
    s=re.sub(r'^/--.*?-/',wrap,s,flags=re.S|re.M)
    def mwrap(m):
        t=m.group(0)
        if all(len(l)<=100 for l in t.split('\n')): return t
        out=[]
        for par in re.split(r'\n\n',t):
            if all(len(l)<=100 for l in par.split('\n')) or re.search(r'^\s*[*#-] ',par,flags=re.M): out.append(par); continue
            end=par.endswith('\n-/'); b=' '.join((par[:-3] if end else par).split())
            out.append('\n'.join(textwrap.wrap(b,99,break_long_words=False,break_on_hyphens=False))+('\n-/' if end else ''))
        return '\n\n'.join(out)
    s=re.sub(r'^/-!.*?-/',mwrap,s,flags=re.S|re.M)
    s=re.sub(r'\n{3,}','\n\n',s)
    open(L+n+'.lean','w',encoding='utf-8',newline='\n').write(s)
    for i,l in enumerate(s.split('\n'),1):
        if len(l)>100: print(n,i,l)
