#!/bin/sh
# chk.sh NAME... : compile in the given order; fix `show` warnings; print only problems
S=/c/Users/27621/AppData/Local/Temp/claude/s/058119229284/scratchpad/p2
PY="/c/Users/27621/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe -I"; export PYTHONDONTWRITEBYTECODE=1
for n in "$@"; do
  o=$(T=${T:-280} sh $S/lean.sh $n)
  if echo "$o" | grep -q "The .show. tactic\|missing space in the source"; then echo "$o" | $PY $S/py/shw.py; o=$(T=${T:-280} sh $S/lean.sh $n); fi
  echo "$o" | grep -v "^Note:\|^Hint\|^$\|^\[done" | cut -c1-220 | head -${H:-25}
  [ $S/lib/P2/$n.lean -nt $S/lib/P2/$n.olean ] && { echo "NOT COMPILED: $n (stopped)"; exit 1; }
done
echo "checked: $*"
