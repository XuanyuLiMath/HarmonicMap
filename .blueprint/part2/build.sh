#!/bin/sh
# full build that occupies one slot of the queue (the slot is refreshed so that it does not look stale)
S=/c/Users/27621/AppData/Local/Temp/claude/s/058119229284/scratchpad/p2
mkdir -p $S/slots
slot=
while [ -z "$slot" ]; do mkdir -p $S/slots
  for i in 1 2 3; do mkdir $S/slots/$i 2>/dev/null && { slot=$S/slots/$i; break; }; done
  [ -z "$slot" ] && sleep 1
done
( while [ -d $slot ]; do echo $(($(date +%s)+90)) > $slot.exp; sleep 30; done ) &
K=$!
cd /d/27621/lean/HarmonicMap
LEAN_NUM_THREADS=2 lake build ${1:-HarmonicMap} > $S/build.log 2>&1
echo "exit $?" >> $S/build.log
kill $K 2>/dev/null; rmdir $slot
grep -v "^✔\|^ℹ\|^trace" $S/build.log | tail -${2:-45}
