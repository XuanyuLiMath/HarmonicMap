# instdoc.py FILE THEOREM : keep the docstring of the repository version of a target theorem in the scratch file
import sys,json,re
B='C:/Users/27621/AppData/Local/Temp/claude/s/058119229284/scratchpad/p2/'; n,t=sys.argv[1:3]
F=json.load(open(B+'py/fin.json')); R=open('D:/27621/lean/HarmonicMap/HarmonicMap/'+F[n]+'.lean',encoding='utf-8').read().replace('\r\n','\n')
def doc(s):
    j=s.index('theorem '+t+' '); i=s.rindex('/-- ',0,j); k=s.index('-/',i)+3; return i,k
p=B+'lib/P2/'+n+'.lean'; s=open(p,encoding='utf-8').read()
a,b=doc(R); c,d=doc(s); s=s[:c]+R[a:b]+s[d:]
open(p,'w',encoding='utf-8',newline='\n').write(s); print('docstring kept')
