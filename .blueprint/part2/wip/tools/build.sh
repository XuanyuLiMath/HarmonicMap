#!/bin/sh
# full build that occupies two slots of the queue (it compiles two files at the same time)
S=/c/Users/27621/AppData/Local/Temp/claude/s/058119229284/scratchpad/p2
mkdir -p $S/slots
take() { while :; do for i in 1 2 3; do mkdir $S/slots/$i 2>/dev/null && { echo $(($(date +%s)+90)) > $S/slots/$i.exp; echo $S/slots/$i; return; }; done; sleep 1; done; }
a=$(take)
( while [ -d $a ]; do echo $(($(date +%s)+90)) > $a.exp; sleep 30; done ) &
K=$!
b=$(take)
( while [ -d $b ]; do echo $(($(date +%s)+90)) > $b.exp; sleep 30; done ) &
K2=$!
trap 'kill $K $K2 2>/dev/null; rmdir $a $b 2>/dev/null' EXIT INT TERM
cd /d/27621/lean/HarmonicMap
LEAN_NUM_THREADS=2 lake build ${1:-HarmonicMap} > $S/build.log 2>&1
if grep -q "bad_alloc\|failed to read file\|Resource temporarily" $S/build.log; then sleep 15; LEAN_NUM_THREADS=2 lake build ${1:-HarmonicMap} > $S/build.log 2>&1; fi
echo "exit $?" >> $S/build.log
grep -v "^✔\|^ℹ\|^trace" $S/build.log | tail -${2:-45}
