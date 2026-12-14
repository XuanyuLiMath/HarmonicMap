#!/bin/sh
# For every non-leaf node: list project theorems/lemmas cited in its proof body that are NOT among its BLUEPRINT
# children (EXTRA = uses a non-child: a violation unless private helper in the same file), and children never cited
# (UNUSED = surplus edge, advisory). Run from the project root.
tr -d '\r' < BLUEPRINT.md | awk -f .blueprint/graph.awk > /tmp/cc_graph.txt
grep -rhoE "^(private |protected )?(theorem|lemma) [A-Za-z0-9_.']+" HarmonicMap/ | awk '{print $NF}' | sed 's/.*\.//' | sort -u > /tmp/cc_thms.txt
awk '$1=="S"{s[$2]=$3} $1=="C"{c[$2]=1} END{for(x in s) if(s[x]=="pending" && (x in c)) print x}' /tmp/cc_graph.txt | sort > /tmp/cc_nonleaf.txt
while read id; do
  decl=$(awk -v n="$id" '$1=="D" && $2==n {print $3}' /tmp/cc_graph.txt); file=${decl%%:*}; short=${decl##*.}
  kids=$(awk -v n="$id" '$1=="C" && $2==n {print $3}' /tmp/cc_graph.txt | while read k; do awk -v n="$k" '$1=="D" && $2==n {print $3}' /tmp/cc_graph.txt | sed 's/.*\.//'; done | sort -u)
  body=$(tr -d '\r' < "$file" | awk -v n="$short" '$0 ~ "^(private )?(theorem|lemma) "n"([ \t]|$)" {on=1; print; next} on && /^(@\[|\/--|theorem |lemma |def |noncomputable |instance |end |section |namespace |private theorem |private lemma |set_option )/ {exit} on {print}')
  cited=$(printf '%s\n' "$body" | grep -oE "[A-Za-z_][A-Za-z0-9_.']*" | sed 's/.*\.//' | sort -u | comm -12 - /tmp/cc_thms.txt | grep -vx "$short")
  privs=$(tr -d '\r' < "$file" | grep -oE "^private (theorem|lemma) [A-Za-z0-9_']+" | awk '{print $3}' | sort -u)
  extra=$(printf '%s\n' "$cited" | comm -23 - <(printf '%s\n' "$kids") | comm -23 - <(printf '%s\n' "$privs") | tr '\n' ' ')
  unused=$(printf '%s\n' "$kids" | comm -23 - <(printf '%s\n' "$cited") | tr '\n' ' ')
  printf '%-48s EXTRA:[%s] UNUSED:[%s]\n' "$id" "$extra" "$unused"
done < /tmp/cc_nonleaf.txt
