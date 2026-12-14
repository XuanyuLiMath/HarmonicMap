# args: node id, op (add|del), parent ; operate on the first "parents: [...]" line (possibly multi-line) after "### node"
BEGIN { innode = 0; done = 0 }
{
  line = $0
  if (line ~ /^### /) { innode = ($2 == node) ; }
  if (innode && !done && index(line, "parents: [") > 0) {
    # gather possibly multi-line list
    buf = line
    while (index(buf, "]") == 0 || index(buf, "]") < index(buf, "parents: [")) { if ((getline nxt) <= 0) break; buf = buf "\n" nxt }
    pre = substr(buf, 1, index(buf, "parents: [") + 9)
    rest = substr(buf, index(buf, "parents: [") + 10)
    lst = substr(rest, 1, index(rest, "]") - 1); post = substr(rest, index(rest, "]"))
    gsub(/\n[ ]*/, " ", lst)
    n = split(lst, arr, ","); out = ""
    for (i = 1; i <= n; i++) { x = arr[i]; gsub(/^[ \t]+|[ \t]+$/, "", x); if (x == "" ) continue; if (op == "del" && x == par) continue; out = out (out == "" ? "" : ", ") x }
    if (op == "add") out = out (out == "" ? "" : ", ") par
    print pre out post; done = 1; next
  }
  print line
}
