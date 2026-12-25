#!/bin/sh
# forward.sh NAME... : after a successful build, replace the scratch copies by forwarders and compile them
S=/c/Users/27621/AppData/Local/Temp/claude/s/058119229284/scratchpad/p2
PY="/c/Users/27621/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe -I"; export PYTHONDONTWRITEBYTECODE=1
cd $S/lib/P2; for n in "$@"; do cp $n.lean $S/done/; done
$PY $S/py/fwd.py "$@"; for n in "$@"; do sh $S/lean.sh $n | grep -v "^\[done"; done
for n in "$@"; do rm -f /d/27621/lean/HarmonicMap/.blueprint/part2/wip/$n.lean; done; echo forwarded
