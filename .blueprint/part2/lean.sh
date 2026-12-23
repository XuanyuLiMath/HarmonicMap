#!/bin/sh
# usage: sh lean.sh NAME      compiles lib/P2/NAME.lean as module P2.NAME (olean next to it).
# At most four Lean processes run at the same time; the script waits for a free slot and free memory.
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
while [ -z "$slot" ]; do mkdir -p $S/slots
  for i in 1 2 3 4; do
    d=$S/slots/$i
    # the page file must have room: MemFree + SwapFree (MB)
    if [ $i -ge 2 ] && [ "$(awk '/MemFree|SwapFree/{a+=$2} /MemFree/{m=$2} END{print (m<2300000)?0:int(a/1024)}' /proc/meminfo)" -lt 5500 ]; then continue; fi
    if mkdir $d 2>/dev/null; then slot=$d; break; fi
    # a slot older than four minutes is stale
    if [ -n "$(find $d -maxdepth 0 -mmin +4 2>/dev/null)" ]; then rmdir $d 2>/dev/null; fi
  done
  [ -z "$slot" ] && { n=$((n+1)); [ $n -gt 170 ] && { echo "NO FREE LEAN SLOT, try again"; exit 9; }; sleep 3; }
done
trap 'rmdir $slot 2>/dev/null' EXIT INT TERM
cd /d/27621/lean/HarmonicMap || exit 1
LEAN_PATH="$LP" LEAN_NUM_THREADS=${N:-2} timeout ${T:-115} /c/Users/27621/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean.exe --root=$R -o $R/P2/$1.olean -i $R/P2/$1.ilean $R/P2/$1.lean > $S/lib/P2/$1.out 2>&1
sed "s#$R/P2/##" $S/lib/P2/$1.out
if grep -q "failed to read file" $S/lib/P2/$1.out; then echo "(memory was short: run the same command again)"; fi
rm -f $S/lib/P2/$1.out
echo "[done $1]"
