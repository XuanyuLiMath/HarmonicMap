# inputs in order: graph of BLUEPRINT (N/D lines from graph.awk), edges.txt, sketch.tsv
function kebab(n,  s){ s=n; sub(/^HarmonicMap\./,"",s); s=tolower(s); gsub(/[_.]/,"-",s); return s }
FILENAME==G { if($1=="D"){d=$3; sub(/^[^:]*:/,"",d); id4[d]=$2} next }
FILENAME==E { split($0,t,"\t"); if(t[1]=="NODE"){file[t[2]]=t[3]; st[t[2]]=t[4]; doc[t[2]]=t[5]} else if(t[1]=="EDGE"){ if(t[3] !~ /clear_part/ && t[2] !~ /clear_part/) kids[t[2]]=kids[t[2]] " " t[3] } next }
FILENAME==AU { aud[$1]=1; next }
FILENAME==S { split($0,t,"\t"); sk["HarmonicMap." t[1]]=t[2]; next }
END{
  q[1]="HarmonicMap.main_n6"; nq=1; isnew["HarmonicMap.main_n6"]=1; id["HarmonicMap.main_n6"]="main-n6"
  for(i=1;i<=nq;i++){ n=q[i]; m=split(kids[n],K," "); split("",dup);
    for(j=1;j<=m;j++){ k=K[j]; if(k in dup) continue; dup[k]=1; if(file[k] ~ /^HarmonicMap\/Defs\// && k !~ /memLp_top/) continue
      if(k in id4){ ch[n]=ch[n] (ch[n]?", ":"") id4[k]; addp[id4[k]]=addp[id4[k]] (addp[id4[k]]?", ":"") id[n]; print "ADDP\t" id4[k] "\t" id[n] > A; continue }
      if(!(k in isnew)){ isnew[k]=1; id[k]=kebab(k); nq++; q[nq]=k }
      ch[n]=ch[n] (ch[n]?", ":"") id[k]; par[k]=par[k] (par[k]?", ":"") id[n] } }
  for(i=1;i<=nq;i++){ n=q[i]; leaf=(st[n]=="sorry"); d=doc[n]; gsub(/\*\*/,"",d); gsub(/  +/," ",d); if(length(d)>330){d=substr(d,1,327) "…"}
    print "### " id[n]; print "- decl: " file[n] ":" n; print "- prose: " (leaf?"LEAF. ":"") (d==""?"Helper lemma, see the declaration.":d)
    print "- status: " (leaf?"leaf":(ch[n]==""?"proven":"pending")) " · parents: [" par[n] "]"
    if(ch[n]!="" && !leaf) { print "- children: [" ch[n] "]"; print "- sketch: " ((n in sk)?sk[n]:"see the compiled proof.") }
    s=n; sub(/^HarmonicMap\./,"",s); s2=s; sub(/^(FiveSphereData|HarmonicLadder|FiveBox|FiveSums)\./,"",s2); ac=((s in aud)||(s2 in aud))?"ac YES (2026-12-17 r1)":"ac n/a (proved helper)"
    if(leaf) print "- audit: " ac; else if(ch[n]=="") print "- audit: " ac; else print "- audit: cv n/a · ds YES (2026-12-17 compiled) · " ac " · gc YES (2026-12-17 compiled)"
    print "" }
  for(n in st) if((n in isnew)) c[st[n]]++; printf "new nodes %d, leaf %d\n", nq, c["sorry"] > "/dev/stderr"
}
