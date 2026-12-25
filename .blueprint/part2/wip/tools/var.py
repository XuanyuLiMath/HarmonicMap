import math,random
# sphere averages through Z: E phi, E phi^3 with s-substitution
def Z(x,t):
    p=1.0
    for a in x: p*=1+a*t
    return p**-.5
N=400
# map t = (v/(1-v))^2, v in (0,1), Gauss-free midpoint with smooth integrand
def moments(x):
    # mu = c1 int t^{-3/2}(1-Z)dt ; omega = c3 int t^{-5/2}(Z-1+3.5 t)dt
    a=b=0;a1=b1=0
    for i in range(N):
        v=(i+.5)/N; s=v/(1-v); t=s*s; w=2*s/(1-v)**2/N
        z=Z(x,t); z1=(1+t)**-3.5
        a+=w*t**-1.5*(1-z); a1+=w*t**-1.5*(1-z1)
        if t>1e-5:
            b+=w*t**-2.5*(z-1+3.5*t); b1+=w*t**-2.5*(z1-1+3.5*t)
        else:
            # second-order term
            S2=sum(q*q for q in x); 
            b+=w*t**-.5*(49/8+S2/4); b1+=w*t**-.5*(49/8+7/4)
    # tails: b has t^{-3/2} tail in t: included through the map
    return a/a1,b/b1
def V(x,r):
    d=sum((q-1)**2 for q in x)/7; mu,om=moments(x)
    return d,2*d/9+4*r*r*(1-mu*mu)-4*r*(om-mu),mu,om
random.seed(1)
print(moments([1]*7), moments([7,0,0,0,0,0,0]))
best={}
def test(x):
    if max(x)>2.6 or min(x)<0: return
    d=sum((q-1)**2 for q in x)/7
    if d>1.35 or d<1e-4: return
    mu,om=moments(x)
    for r in (.85,.9,1):
        v=(2*d/9+4*r*r*(1-mu*mu)-4*r*(om-mu))/d
        for D in (.1176,.2,.4,1.35):
            if d<=D and v>best.get((r,D),(0,))[0]: best[(r,D)]=(v,d,[round(q,3) for q in x])
# two and three value families
for n in range(1,7):
    for i in range(1,60):
        a=2.6*i/59; b=(7-n*a)/(7-n)
        if b>=0: test([a]*n+[b]*(7-n))
for n1 in range(1,6):
    for n2 in range(1,7-n1):
        for i in range(0,14):
            for j in range(0,14):
                a=2.6*i/13;b=2.6*j/13;c=(7-n1*a-n2*b)/(7-n1-n2)
                if 0<=c<=2.6: test([a]*n1+[b]*n2+[c]*(7-n1-n2))
for k in sorted(best): print(k,best[k])
