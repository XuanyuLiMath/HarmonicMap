# lint.py NAME... : checks before installing: long lines, sorry, module doc, docstrings, internal labels
import re,sys
sys.stdout.reconfigure(encoding='utf-8')
L='C:/Users/27621/AppData/Local/Temp/claude/s/058119229284/scratchpad/p2/lib/P2/'
for n in sys.argv[1:]:
    s=open(L+n+'.lean',encoding='utf-8').read(); ls=s.split('\n')
    out=[]
    for i,l in enumerate(ls,1):
        if len(l)>100: out.append(f'{i}: long')
        if re.search(r'\bsorry\b',l): out.append(f'{i}: sorry {l.strip()[:60]}')
        if re.search(r'maxHeartbeats|native_decide|axiom ',l): out.append(f'{i}: FORBIDDEN {l.strip()[:80]}')
        if re.search(r'\*\*\(?[A-Z]{1,3}\d+[a-z]?\)?|\([A-Z]{1,2}\d+[a-z]?\)|\b(lemma|group|Group|step|Step|plan|Plan|prover|Prover|agent|helper file|posit|POSIT|stub|Stub)\b',l) and not re.search(r'\((E\.|main)',l): out.append(f'{i}: label? {l.strip()[:110]}')
        elif re.search(r'(?<![A-Za-z_`.(\'])\b([A-HJ-Z]\d{1,2}[a-z]?)\b(?!`)',l) and ('/-' in l or l.startswith('--') or '--' in l or not re.search(r'[:=⟪]',l)): out.append(f'{i}: label? {l.strip()[:110]}')
    if '/-!' not in s: out.append('no module docstring')
    # theorems without docstring
    for i,l in enumerate(ls):
        if re.match(r'(@\[[^\]]*\] )?(theorem|lemma|noncomputable def|def|structure|inductive) ',l):
            j=i-1
            while j>=0 and (ls[j].startswith('set_option') or ls[j].startswith('omit') or ls[j].startswith('@[') or ls[j].startswith('open ') and ls[j].endswith(' in')): j-=1
            if j<0 or not ls[j].rstrip().endswith('-/'): out.append(f'{i+1}: no doc {l[:80]}')
    print('==',n,len(ls)); 
    for o in out: print('  ',o)
