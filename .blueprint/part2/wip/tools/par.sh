#!/bin/sh
# par.sh NAME...  compiles independent modules, at most J (default 2) at the same time; the queue allows three in total
S=/c/Users/27621/AppData/Local/Temp/claude/s/058119229284/scratchpad/p2
printf '%s\n' "$@" | xargs -P ${J:-2} -I{} sh -c "sh $S/lean.sh {} > $S/tmp/{}.par 2>&1"
for n in "$@"; do cut -c1-${W:-240} $S/tmp/$n.par | head -${H:-60}; rm -f $S/tmp/$n.par; done
