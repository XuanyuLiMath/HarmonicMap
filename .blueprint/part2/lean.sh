#!/bin/sh
# usage: sh lean.sh NAME      compiles lib/P2/NAME.lean as module P2.NAME (olean next to it).
# At most three Lean processes run at the same time; the script waits for a free slot and free memory.
S=/c/Users/27621/AppData/Local/Temp/claude/s/058119229284/scratchpad/p2
R=$(cygpath -m "$S/lib")
[ -f "$S/lib/P2/$1.lean" ] || { echo "no file lib/P2/$1.lean"; exit 2; }
mkdir -p $S/slots
slot=
n=0
while [ -z "$slot" ]; do mkdir -p $S/slots
  for i in 1 2 3 4; do
    d=$S/slots/$i
    if [ $i -ge 3 ] && [ "$(awk '/MemFree/{print int($2/1024)}' /proc/meminfo)" -lt 2600 ]; then continue; fi
    if mkdir $d 2>/dev/null; then slot=$d; break; fi
    # a slot older than four minutes is stale
    if [ -n "$(find $d -maxdepth 0 -mmin +4 2>/dev/null)" ]; then rmdir $d 2>/dev/null; fi
  done
  [ -z "$slot" ] && { n=$((n+1)); [ $n -gt 230 ] && { echo "NO FREE LEAN SLOT, try again"; exit 9; }; sleep 2; }
done
trap 'rmdir $slot 2>/dev/null' EXIT INT TERM
cd /d/27621/lean/HarmonicMap || exit 1
P=$(lake env printenv LEAN_PATH)
LEAN_NUM_THREADS=${N:-2} timeout ${T:-115} lake env sh -c "LEAN_PATH='$R;$P' lean --root=$R -o $R/P2/$1.olean -i $R/P2/$1.ilean $R/P2/$1.lean" 2>&1 | sed "s#$R/P2/##"
echo "[done $1]"
