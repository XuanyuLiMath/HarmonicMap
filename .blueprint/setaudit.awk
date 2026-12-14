# Set one audit field on one node: awk -v node=ID -v field=ds|ac|cv|gc -v val='YES (2026-12-14 r1)' -f .blueprint/setaudit.awk BLUEPRINT.md
# Rewrites "<field> NO|YES…" in the first line of the node's section that contains "audit:".
BEGIN { innode = 0; done = 0 }
{
  line = $0
  if (line ~ /^### /) { innode = ($2 == node) }
  if (innode && !done && index(line, "audit:") > 0) {
    pat = field " (NO|YES|n\\/a)( \\([^)]*\\))?"
    if (match(line, pat)) { line = substr(line, 1, RSTART - 1) field " " val substr(line, RSTART + RLENGTH); done = 1 }
    else if (match(line, "audit:")) { line = line " · " field " " val; done = 1 }
  }
  print line
}
