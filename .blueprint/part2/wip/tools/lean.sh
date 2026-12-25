#!/bin/sh
# usage: sh lean.sh NAME      compiles lib/P2/NAME.lean as module P2.NAME (olean next to it).
# At most three Lean processes run at the same time; the script waits for a free slot and free memory.
# It calls the compiler directly (no `lake env`, which would keep 1 GB of memory).
S=/c/Users/27621/AppData/Local/Temp/claude/s/058119229284/scratchpad/p2
R=$(cygpath -m "$S/lib")
[ -f "$S/lib/P2/$1.lean" ] || { echo "no file lib/P2/$1.lean"; exit 2; }
H=D:/27621/lean/HarmonicMap/.lake
LP="$R"
for p in Cli batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible mathlib; do LP="$LP;$H/packages/$p/.lake/build/lib/lean"; done
LP="$LP;$H/build/lib/lean"
slot=
n=0
T=${T:-115}
[ "$T" -gt 300 ] && T=300
while [ -z "$slot" ]; do
  now=$(date +%s)
  for i in 1 2 3; do
    d=$S/slots/$i
    if mkdir $d 2>/dev/null; then slot=$d; echo $((now+T+60)) > $S/slots/$i.exp; break; fi
    # a slot is freed only after the time limit of its owner
    x=0; [ -f $S/slots/$i.exp ] && read x < $S/slots/$i.exp
    [ "$now" -gt "${x:-0}" ] && rmdir $d 2>/dev/null
  done
  [ -z "$slot" ] && { n=$((n+1)); [ $n -gt 105 ] && { echo "NO FREE LEAN SLOT, try again"; exit 9; }; sleep 5; }
done
trap 'rmdir $slot 2>/dev/null' EXIT INT TERM
cd /d/27621/lean/HarmonicMap || exit 1
for try in 1 2 3; do
LEAN_PATH="$LP" LEAN_NUM_THREADS=${N:-2} timeout $T /c/Users/27621/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean.exe -Dpp.unicode.fun=true -DrelaxedAutoImplicit=false -Dweak.linter.mathlibStandardSet=true -Dweak.linter.style.header=false -DmaxSynthPendingDepth=3 --root=$R -o $R/P2/$1.olean -i $R/P2/$1.ilean $R/P2/$1.lean > $S/lib/P2/$1.out 2>&1
rc=$?
grep -q "failed to read file" $S/lib/P2/$1.out || break
sleep 8
done
sed "s#$R/P2/##" $S/lib/P2/$1.out
if grep -q "failed to read file" $S/lib/P2/$1.out; then echo "(memory was short: run the same command again)"; fi
rm -f $S/lib/P2/$1.out
[ "$rc" = 124 ] && echo "TIMEOUT: $1 was stopped after $T seconds and is NOT compiled: split it into smaller files (or use T=300)"
echo "[done $1]"
