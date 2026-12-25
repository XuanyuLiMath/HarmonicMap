# fwd.py NAME... : replace installed P2 modules by forwarders to the repository modules
import json,sys
B='C:/Users/27621/AppData/Local/Temp/claude/s/058119229284/scratchpad/p2/'; L=B+'lib/P2/'
F=json.load(open(B+'py/fin.json'))
for n in sys.argv[1:]:
    open(L+n+'.lean','w',encoding='utf-8',newline='\n').write('module\n\npublic import HarmonicMap.'+F[n].replace('/','.')+'\n\n/-! Installed in the repository: this file only forwards to it. -/\n')
