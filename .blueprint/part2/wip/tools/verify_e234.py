from fractions import Fraction as F
import importlib.util, sys, os
spec = importlib.util.spec_from_file_location("vd", os.path.join(os.path.dirname(__file__),"verify_de.py"))
# instead, redefine Poly here (avoid running verify_de main)
class Poly:
    def __init__(s,nv,d=None): s.nv=nv; s.d={} if d is None else dict(d)
    @staticmethod
    def const(nv,c):
        p=Poly(nv); 
        if c!=0: p.d[(0,)*nv]=F(c)
        return p
    @staticmethod
    def var(nv,i):
        p=Poly(nv); e=[0]*nv; e[i]=1; p.d[tuple(e)]=F(1); return p
    def __add__(s,o):
        if not isinstance(o,Poly): o=Poly.const(s.nv,o)
        r=Poly(s.nv,s.d)
        for k,v in o.d.items(): r.d[k]=r.d.get(k,F(0))+v
        return r._c()
    __radd__=__add__
    def __sub__(s,o):
        if not isinstance(o,Poly): o=Poly.const(s.nv,o)
        return s+o*F(-1)
    def __rsub__(s,o): return (s*F(-1))+o
    def __mul__(s,o):
        if not isinstance(o,Poly):
            r=Poly(s.nv)
            for k,v in s.d.items(): r.d[k]=v*F(o)
            return r._c()
        r=Poly(s.nv)
        for k1,v1 in s.d.items():
            for k2,v2 in o.d.items():
                k=tuple(a+b for a,b in zip(k1,k2)); r.d[k]=r.d.get(k,F(0))+v1*v2
        return r._c()
    __rmul__=__mul__
    def _c(s): s.d={k:v for k,v in s.d.items() if v!=0}; return s
    def __eq__(s,o):
        if not isinstance(o,Poly): o=Poly.const(s.nv,o)
        return (s-o).d=={}
    def __repr__(s): return str(s.d)
def V(nv,i): return Poly.var(nv,i)

print("===== E2 pointwise identity =====")
# 4.81*x*(x^2-2.44x+1.6644) - 1 == 4.81*(x-0.16)*(x-1.14)^2 + 0.00017216
nv=1; x=V(1,0)
L = F('4.81')*x*(x*x - F('2.44')*x + F('1.6644')) - 1
R = F('4.81')*(x-F('0.16'))*(x-F('1.14'))*(x-F('1.14')) + F('0.00017216')
print("E2 poly id:", L==R, "" if L==R else (L-R).d)
# sum bound numeric: 4.81*(1.5708 + 7d), d<0.1176
val = F('4.81')*(F('1.5708') + 7*F('0.1176'))
print("E2 sum max =", float(val), "<= 11.52 :", val<=F('11.52'))

print("\n===== E3 identities =====")
# c = (0.6 + tau*(1/x - 1))^2 * x ; with v=1/x (v*x=1), alpha = 0.6 - tau
# claim1: c = alpha^2 x + 2 tau alpha + tau^2 v
# claim2: c - 0.36 = (x-1)(alpha^2 - tau^2 v)
# work in vars x, v, tau with relation v*x=1 ; verify as identity using v*x->1
nv=3; x=V(3,0); v=V(3,1); tau=V(3,2)
alpha = F('0.6') - tau
# c with (1/x) replaced by v: (0.6 + tau*(v-1))^2 * x
c = (F('0.6') + tau*(v-1))*(F('0.6') + tau*(v-1))*x
claim1 = alpha*alpha*x + 2*tau*alpha + tau*tau*v
# reduce using x*v = 1: substitute? We'll compare c-claim1 and check it's multiple of (x*v-1)
diff1 = c - claim1
# divide-check: every monomial with x*v factor... just evaluate diff1 under x*v=1 by reducing powers
def reduce_xv(p):
    # replace x^a v^b -> x^(a-b) if a>=b else v^(b-a), using xv=1
    r=Poly(3)
    for (ex,ev,et),cf in p.d.items():
        m=min(ex,ev); ex2=ex-m; ev2=ev-m
        k=(ex2,ev2,et); r.d[k]=r.d.get(k,F(0))+cf
    return r._c()
print("E3 claim1 (c=alpha^2 x+2 tau alpha+tau^2 v):", reduce_xv(diff1)==Poly.const(3,0), reduce_xv(diff1).d)
claim2 = (x-1)*(alpha*alpha - tau*tau*v)
diff2 = (c - F('0.36')) - claim2
print("E3 claim2 (c-0.36=(x-1)(alpha^2-tau^2 v)):", reduce_xv(diff2)==Poly.const(3,0), reduce_xv(diff2).d)
# claim3: c = 0.36 x + 1.2 tau (1-x) + tau^2 (1-x)^2 v
claim3 = F('0.36')*x + F('1.2')*tau*(1-x) + tau*tau*(1-x)*(1-x)*v
diff3 = c - claim3
print("E3 claim3 (c=0.36x+1.2tau(1-x)+tau^2(1-x)^2 v):", reduce_xv(diff3)==Poly.const(3,0), reduce_xv(diff3).d)
# last: (0.6+tau(v-1)) x = 0.6 x + tau(1-x)
claimL = F('0.6')*x + tau*(1-x)
diffL = (F('0.6')+tau*(v-1))*x - claimL
print("E3 last ((0.6+tau(v-1))x=0.6x+tau(1-x)):", reduce_xv(diffL)==Poly.const(3,0), reduce_xv(diffL).d)
