#!/bin/sh
# Gate: the declarations whose bodies contain `sorry` must be exactly the BLUEPRINT `leaf` nodes (by decl short name).
tr -d '\r' < BLUEPRINT.md | awk -f .blueprint/graph.awk > /tmp/sl_graph.txt
awk '$1=="S" && $3=="leaf"{l[$2]=1} $1=="D"{d[$2]=$3} END{for(x in l) print d[x]}' /tmp/sl_graph.txt | sed 's/.*\.//' | sort -u > /tmp/sl_leafdecls.txt
for f in $(find HarmonicMap -name '*.lean'); do tr -d '\r' < "$f" | awk -v F="$f" '
  /^(private |protected )?(noncomputable )?(theorem|lemma|def|instance|abbrev) / {name=$0; sub(/^(private |protected )?(noncomputable )?(theorem|lemma|def|instance|abbrev) /,"",name); sub(/[ :(\[{].*/,"",name)}
  /\<sorry\>/ && $0 !~ /^[ \t]*--/ && name != "" {print name}'; done | sed 's/.*\.//' | sort -u > /tmp/sl_sorrydecls.txt
echo "leaf nodes with a decl: $(wc -l < /tmp/sl_leafdecls.txt); declarations containing sorry: $(wc -l < /tmp/sl_sorrydecls.txt)"
echo "sorry in a NON-leaf declaration:"; comm -13 /tmp/sl_leafdecls.txt /tmp/sl_sorrydecls.txt
echo "leaf with no sorry (already proved or decl mismatch):"; comm -23 /tmp/sl_leafdecls.txt /tmp/sl_sorrydecls.txt
