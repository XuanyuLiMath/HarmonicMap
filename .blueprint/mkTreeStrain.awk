# Nodes of "Headline 4" (strain inequality). Inputs in order: G = graph of BLUEPRINT.md without this section (graph.awk), E = output of
# edgesStrain.lean, S = sketches (name TAB text). Sets A = file for the parent links to add to reused nodes, AU = audit text.
function kebab(n,  s){ s=n; sub(/^HarmonicMap\./,"",s); s=tolower(s); gsub(/₁/,"1",s); gsub(/₂/,"2",s); gsub(/[_.]/,"-",s); return s }
FILENAME==G { if($1=="D"){d=$3; sub(/^[^:]*:/,"",d); id4[d]=$2} next }
FILENAME==E { split($0,t,"\t"); if(t[1]=="NODE"){file[t[2]]=t[3]; st[t[2]]=t[4]; doc[t[2]]=t[5]} else if(t[1]=="EDGE") kids[t[2]]=kids[t[2]] " " t[3]; next }
FILENAME==S { split($0,t,"\t"); sk["HarmonicMap." t[1]]=t[2]; next }
END{
  nq=split("HarmonicMap.strain_inequality HarmonicMap.strain_inequality_six",q," "); for(i=1;i<=nq;i++){isnew[q[i]]=1; id[q[i]]=kebab(q[i])}
  for(i=1;i<=nq;i++){ n=q[i]; m=split(kids[n],K," "); split("",dup);
    for(j=1;j<=m;j++){ k=K[j]; if(k in dup) continue; dup[k]=1; if(k ~ /_private/) { m2=split(kids[k],K2," "); for(l=1;l<=m2;l++) K[++m]=K2[l]; continue }
      if(k in id4){ ch[n]=ch[n] (ch[n]?", ":"") id4[k]; print id4[k] "\t" id[n] > A; continue }
      if(!(k in file) || file[k] !~ /TensorField|OrthonormalTrace|TraceFree|Link\/Hessian|Strain/){ if(!(k in infra)){infra[k]=1; print "UNLISTED " k > "/dev/stderr"} continue }
      if(!(k in isnew)){ isnew[k]=1; id[k]=kebab(k); nq++; q[nq]=k }
      ch[n]=ch[n] (ch[n]?", ":"") id[k]; par[k]=par[k] (par[k]?", ":"") id[n] } }
  for(i=1;i<=nq;i++){ n=q[i]; leaf=(st[n]=="sorry"); c[leaf?"leaf":(ch[n]==""?"proven":"pending")]++; d=doc[n]; gsub(/\*\*/,"",d); gsub(/  +/," ",d); sub(/ $/,"",d); if(length(d)>420) d=substr(d,1,417) "…"
    print "### " id[n]; print "- decl: " file[n] ":" n; print "- prose: " (leaf?"LEAF. ":"") d
    print "- status: " (leaf?"leaf":(ch[n]==""?"proven":"pending")) " · parents: [" par[n] "]"
    if(ch[n]!="" && !leaf){ print "- children: [" ch[n] "]"; print "- sketch: " ((n in sk)?sk[n]:"direct from the children, see the compiled proof.") }
    print "- audit: cv n/a · ds " (leaf||ch[n]==""?"n/a":"YES (compiled)") " · ac " AU " · gc " (leaf||ch[n]==""?"n/a":"YES (compiled)"); print "" }
  s=""; for(x in c) s=s " " x "=" c[x]; print "new nodes " nq ":" s > "/dev/stderr"
}
