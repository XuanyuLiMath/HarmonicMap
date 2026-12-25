import math
exec(open('var.py').read().split("random.seed(1)")[0])
def logs(x):
    # E log tau, E tau log tau
    a=0;b=[0]*7
    for i in range(N):
        v=(i+.5)/N; s=v/(1-v); t=s*s; w=2*s/(1-v)**2/N/t
        z=Z(x,t); a+=w*((1+t)**-3.5-z)
        for j in range(7): b[j]+=w*((1+t)**-4.5-z/(1+x[j]*t))
    return a,sum(x[j]*b[j] for j in range(7))/7
best={}
def test(x):
    if max(x)>2.6 or min(x)<0: return
    d=sum((q-1)**2 for q in x)/7
    if d>1.35 or d<1e-3: return
    mu,om=moments(x); l,tl=logs(x)
    I=3.5*(tl-l)
    for r in (.85,.9,1):
        P=(4/14)*(7*d/9-2*r*7*(om-mu)+r*r*I)/d
        for D in (.1176,.2,.4,1.35):
            if d<=D and P>best.get((r,D),(0,))[0]: best[(r,D)]=(round(P,5),round(d,4),[round(q,3) for q in x],'I/d',round(I/d,4))
for n in range(1,7):
    for i in range(1,40):
        a=2.6*i/39; b=(7-n*a)/(7-n)
        if b>=0: test([a]*n+[b]*(7-n))
for n1 in range(1,6):
    for n2 in range(1,7-n1):
        for i in range(0,14):
            for j in range(0,14):
                a=2.6*i/13;b=2.6*j/13;c=(7-n1*a-n2*b)/(7-n1-n2)
                if 0<=c<=2.6: test([a]*n1+[b]*n2+[c]*(7-n1-n2))
for k in sorted(best): print(k,best[k])
