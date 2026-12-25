#!/bin/sh
# copy the finished scratch modules (compiled, without sorry) into the repository as a safety copy
S=/c/Users/27621/AppData/Local/Temp/claude/s/058119229284/scratchpad/p2; W=/d/27621/lean/HarmonicMap/.blueprint/part2/wip
mkdir -p $W
for f in $S/lib/P2/*.lean; do b=$(basename $f .lean)
 case $b in Work_*|Stub_*|ColumnForms|ColumnFormula|OmittedColumns|LinearHeight|EightScalar|FirstColumn|EightColumns|Exclusion|RadialIsometry) continue;; esac
 grep -q "only forwards to it" $f && continue
 o=$S/lib/P2/$b.olean; [ -f $o ] || continue; [ $f -nt $o ] && continue; grep -q "^ *sorry\|:= sorry\|by sorry" $f && continue
 cmp -s $f $W/$b.lean || cp $f $W/$b.lean; done
ls $W | wc -l
