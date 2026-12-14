#!/bin/sh
# Orchestrator gate for one filled file, before committing it.
# Usage: sh .blueprint/filecheck.sh <file.lean> [--no-compile]
#  1. every declaration header present at HEAD is unchanged (keyword .. ':=' , whitespace-normalised) and not removed;
#     new declarations are listed with their visibility;
#  2. forbidden tokens in added lines;
#  3. remaining sorry lines;
#  4. scratch compile with the lakefile options + `#print axioms` for every leaf of the file (from BLUEPRINT.md).
F="$1"
cd "$(dirname "$0")/.." || exit 2
S="C:/Users/27621/AppData/Local/Temp/claude/s/815524904363/scratchpad/fill/check"
mkdir -p "$S"
headers() {
  tr -d '\r' | awk '
    function flush() { if (name != "") { gsub(/[ \t]+/, " ", hdr); print name "\t" vis "\t" hdr }; name = "" }
    {
      line = $0
      if (name != "") {
        i = index(line, ":=")
        if (i > 0) { hdr = hdr " " substr(line, 1, i - 1); flush(); next }
        hdr = hdr " " line; next
      }
      if (match(line, /^(@\[[^]]*\] *)?((private|protected|noncomputable|nonrec|partial) +)*(theorem|lemma|def|instance|abbrev|structure|class|axiom|opaque) /)) {
        vis = (line ~ /private /) ? "private" : "public"
        rest = substr(line, RLENGTH + 1); split(rest, w, /[ \t:({[]/); name = w[1]
        if (name == "" || name ~ /^[:({[]/) name = "anon@" NR
        hdr = line
        i = index(line, ":=")
        if (i > 0) { hdr = substr(line, 1, i - 1); flush() }
      }
    }
    END { flush() }'
}
git show "HEAD:$F" | headers | sort > "$S/head.tsv"
headers < "$F" | sort > "$S/work.tsv"
echo "== numstat: $(git diff --numstat HEAD -- "$F")"
echo "== headers changed or removed (must be empty):"
awk -F'\t' 'NR==FNR { w[$1] = $3; next } { if (!($1 in w)) print "REMOVED " $1; else if (w[$1] != $3) print "CHANGED " $1 }' "$S/work.tsv" "$S/head.tsv"
echo "== new declarations:"
awk -F'\t' 'NR==FNR { h[$1] = 1; next } !($1 in h) { print "  " $2 " " $1 }' "$S/head.tsv" "$S/work.tsv"
echo "== forbidden tokens in added lines (must be empty):"
git diff HEAD -- "$F" | grep '^+' | grep -v '^+++' | grep -nE '\bsorry\b|\badmit\b|^\+ *axiom |native_decide|implemented_by|@\[extern|\bunsafe\b|trustMe|ofReduceBool|^\+ *(class|opaque) |^\+ *import Mathlib *$|#eval|run_cmd|^\+ *(elab|macro|syntax) ' || true
echo "== sorry lines remaining:"
grep -nE ':= sorry|by sorry| sorry$|^\s*sorry\s*$' "$F" || echo "  none"
[ "$2" = "--no-compile" ] && exit 0
B=$(basename "$F" .lean)
cp "$F" "$S/$B.lean"
tr -d '\r' < BLUEPRINT.md | awk -v f="$F" '/^### /{id=$2} /^- decl: /{d=$3; split(d, a, ":"); if (a[1] == f) print a[2]}' | while read -r n; do
  printf '\n#print axioms %s\n' "$n" >> "$S/$B.lean"
done
echo "== compile + axioms:"
lake env lean -Dpp.unicode.fun=true -DrelaxedAutoImplicit=false -Dweak.linter.mathlibStandardSet=true \
  -Dweak.linter.style.header=false -DmaxSynthPendingDepth=3 "$S/$B.lean" 2>&1 \
  | sed "s|$S/||" | grep -v "^\s*$"
echo "== exit: $?"
