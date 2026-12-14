# Parse BLUEPRINT.md nodes: emit "N id", "P id parent", "C id child", "S id status", "D id decl"
function flush_list(kind,   s, n, arr, i, x) {
  s = buf; gsub(/^[^\[]*\[/, "", s); gsub(/\].*$/, "", s)
  n = split(s, arr, ",")
  for (i = 1; i <= n; i++) { x = arr[i]; gsub(/^[ \t]+|[ \t]+$/, "", x); if (x != "") print kind, id, x }
}
/^### / { id = $2; print "N", id; inlist = ""; next }
{
  line = $0
  if (inlist != "") { buf = buf " " line; if (index(line, "]") > 0) { flush_list(inlist); inlist = "" } }
  if (match(line, /parents( \(tentative\))?: \[/)) { buf = substr(line, RSTART); if (index(buf, "]") > 0) flush_list("P"); else inlist = "P" }
  if (match(line, /children( \(tentative\))?: \[/)) { buf = substr(line, RSTART); if (index(buf, "]") > 0) flush_list("C"); else inlist = "C" }
  if (match(line, /status: [a-z]+/)) { st = substr(line, RSTART + 8, RLENGTH - 8); print "S", id, st }
  if (match(line, /^- decl: [^ ]+/)) { print "D", id, substr(line, 9, RLENGTH - 8) }
}
