#!/bin/sh
# Verify glued nodes after a Stage G sweep. For each non-leaf node (pending with children) read its decl,
# extract the declaration body (from `theorem <short>` to the next top-level declaration) and report
# GLUED (no `sorry` token in the body) or SORRY. Then list every `sorry` occurrence in HarmonicMap/ by
# declaration so it can be matched against the leaf set.
# Usage: sh .blueprint/verifyGlue.sh   (run from the project root)
tr -d '\r' < BLUEPRINT.md | awk -f .blueprint/graph.awk > /tmp/vg_graph.txt
awk '$1=="S"{s[$2]=$3} $1=="C"{c[$2]=1} $1=="D"{d[$2]=$3} END{for(x in s) if(s[x]=="pending" && (x in c)) print x, d[x]}' /tmp/vg_graph.txt | sort > /tmp/vg_nonleaf.txt
glued=0; open=0
while read id decl; do
  file=${decl%%:*}; short=${decl##*.}
  body=$(awk -v n="$short" '
    $0 ~ "^(private )?(theorem|lemma) "n"([ \t]|$)" {on=1; print; next}
    on && /^(@\[|\/--|theorem |lemma |def |noncomputable |instance |end |section |namespace |private theorem |private lemma )/ {exit}
    on {print}' "$file")
  if [ -z "$body" ]; then echo "MISSING $id $decl"; open=$((open+1));
  elif printf '%s\n' "$body" | grep -qw sorry; then echo "SORRY   $id"; open=$((open+1));
  else echo "GLUED   $id"; glued=$((glued+1)); fi
done < /tmp/vg_nonleaf.txt
echo "non-leaf glued: $glued, still sorry/missing: $open"
