#!/bin/sh
# Graph audit of BLUEPRINT.md: unique ids, existing link targets, bilateral links, orphans, childless non-leaves, cycles.
tr -d '\r' < BLUEPRINT.md | awk -f .blueprint/graph.awk | awk '
BEGIN{m=split("main-n4 main-n5 main-n6 strain-inequality-six reducedtrace-eq arrayforms-six reducedtrace-add-smul reducedtrace-self reducedbilin-const reducedbilin-conformal integral-currentpairing-comm integral-currentpairing-clm-bounds integrable-currentpairing projection-bounds isometry-or-initialbounds",rr," "); for(i=1;i<=m;i++) root[rr[i]]=1}
$1=="N"{if($2 in N) print "DUP " $2; N[$2]=1} $1=="P"{P[$2","$3]=1; hp[$2]=1} $1=="C"{C[$2","$3]=1; kids[$2]=kids[$2] " " $3} $1=="S"{S[$2]=$3}
END{n=0; for(x in N){n++; st[S[x]]++; if(!(x in hp) && !(x in root)) print "ORPHAN " x; if(S[x]=="pending" && !(x in kids)) print "NOCHILD " x}
 for(e in C){split(e,a,","); if(!(a[2] in N)) print "MISSING " a[2] " child of " a[1]; if(!((a[2]","a[1]) in P)) print "NOPARENT-LINK " a[1] " -> " a[2]}
 for(e in P){split(e,a,","); if(!(a[2] in N)) print "MISSING " a[2] " parent of " a[1]; if(!((a[2]","a[1]) in C)) print "NOCHILD-LINK " a[2] " -> " a[1]}
 for(x in N) deg[x]=0; for(e in C){split(e,a,","); deg[a[2]]++} ch=1; left=n; while(ch){ch=0; for(x in N) if(!(x in done) && deg[x]==0){done[x]=1; left--; ch=1; m=split(kids[x],k," "); for(i=1;i<=m;i++) deg[k[i]]--}} if(left>0) print "CYCLE among " left " nodes";
 printf "nodes %d:", n; for(s in st) printf " %s=%d", s, st[s]; print ""}'
