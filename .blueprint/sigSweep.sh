#!/bin/sh
# Statement sweep: every declaration header in HarmonicMap/ compared with a base commit (default: the pre-fill
# commit). Prints changed or removed headers and new public declarations. Usage: sh .blueprint/sigSweep.sh [base]
B="${1:-a323a35}"
cd "$(dirname "$0")/.." || exit 2
hdr() {
  tr -d '\r' | awk '
    function flush() { if (name != "") { gsub(/[ \t]+/, " ", h); print name "\t" vis "\t" h }; name = "" }
    { if (name != "") { i = index($0, ":="); if (i > 0) { h = h " " substr($0, 1, i - 1); flush() } else h = h " " $0; next }
      if (match($0, /^(@\[[^]]*\] *)?((private|protected|noncomputable|nonrec|partial) +)*(theorem|lemma|def|instance|abbrev|structure|class|axiom|opaque) /)) {
        vis = ($0 ~ /private /) ? "private" : "public"; rest = substr($0, RLENGTH + 1); split(rest, w, /[ \t:({[]/)
        name = (w[1] == "") ? "anon" : w[1]; h = $0; i = index($0, ":=")
        if (i > 0) { h = substr($0, 1, i - 1); flush() } } }
    END { flush() }'
}
T=$(mktemp -d) || exit 2; trap 'rm -rf "$T"' EXIT
for f in $(git ls-files 'HarmonicMap/*.lean'); do
  git show "$B:$f" 2>/dev/null | hdr | sort > "$T/a.tsv"; hdr < "$f" | sort > "$T/b.tsv"
  awk -F'\t' -v f="$f" 'NR==FNR { w[$1]=$3; v[$1]=$2; next } { o[$1]=1; if (!($1 in w)) print f ": REMOVED " $1; else if (w[$1] != $3) print f ": CHANGED " $1 }
    END { for (k in w) if (!(k in o)) if (v[k] == "public") print f ": NEW PUBLIC " k; else n++; if (n) printf "%s: %d new private helpers\n", f, n }' "$T/b.tsv" "$T/a.tsv"
done
