from fractions import Fraction as F
import itertools

# tiny multivariate polynomial over Fraction, vars given by name list
class Poly:
    def __init__(self, nv, d=None):
        self.nv = nv
        self.d = {} if d is None else dict(d)
    def copy(self): return Poly(self.nv, self.d)
    @staticmethod
    def const(nv, c):
        p = Poly(nv)
        if c != 0: p.d[(0,)*nv] = F(c)
        return p
    @staticmethod
    def var(nv, i):
        p = Poly(nv); e=[0]*nv; e[i]=1; p.d[tuple(e)] = F(1); return p
    def __add__(s,o):
        if not isinstance(o,Poly): o = Poly.const(s.nv,o)
        r = Poly(s.nv, s.d)
        for k,v in o.d.items(): r.d[k]=r.d.get(k,F(0))+v
        return r._clean()
    __radd__=__add__
    def __sub__(s,o):
        if not isinstance(o,Poly): o = Poly.const(s.nv,o)
        return s + o*F(-1)
    def __rsub__(s,o): return (s*F(-1)) + o
    def __mul__(s,o):
        if not isinstance(o,Poly):
            r=Poly(s.nv);
            for k,v in s.d.items(): r.d[k]=v*F(o)
            return r._clean()
        r=Poly(s.nv)
        for k1,v1 in s.d.items():
            for k2,v2 in o.d.items():
                k=tuple(a+b for a,b in zip(k1,k2))
                r.d[k]=r.d.get(k,F(0))+v1*v2
        return r._clean()
    __rmul__=__mul__
    def _clean(s):
        s.d={k:v for k,v in s.d.items() if v!=0}; return s
    def __eq__(s,o):
        if not isinstance(o,Poly): o=Poly.const(s.nv,o)
        return (s-o).d=={}
    def __repr__(s): return str(s.d)

def mk(nv, names):
    return [Poly.var(nv,i) for i in range(nv)], names

# ---------- E1 ----------
# variables a, B, P ; t = P - 6B
nv=3
(a,B,P),_ = mk(nv,['a','B','P'])
t = P - 6*B
# Ex = (13.5(1-a)+58.125B)(1-a) - (1-a+.23P)(13.5-4t)(1-a/2)
Ex = (F('13.5')*(1-a)+F('58.125')*B)*(1-a) - (1-a+F('0.23')*P)*(F('13.5')-4*t)*(1-a*F(1,2))
cs = P*F(1,8)+B-a    # ς
RHS = (F('0.05125')*P + F('27.375')*B + F('6.75')*cs + F('6.75')*a*a
       - F('22.125')*a*B - F('4.4475')*a*P + F('0.92')*P*P - F('5.52')*B*P
       + 4*t*(a*a*F(1,2) - F('0.115')*a*P))
print("E1 identity Ex==RHS:", Ex==RHS)
if Ex!=RHS: print("  diff:", (Ex-RHS))

print("\n===== E1 certificate (vars a,B,t ; P=t+6B) =====")
nv=3
(a,B,t),_ = mk(nv,['a','B','t'])
P = t + 6*B
cs = P*F(1,8)+B-a
Ex = (F('0.05125')*P + F('27.375')*B + F('6.75')*cs + F('6.75')*a*a
      - F('22.125')*a*B - F('4.4475')*a*P + F('0.92')*P*P - F('5.52')*B*P
      + 4*t*(a*a*F(1,2) - F('0.115')*a*P))
# certificate: nonneg atoms
cert = (F('0.05125')*P + F('25.2492')*B + F('0.3530225')*P*P + F('6.75')*cs
        + F('6.75')*a*a + 2*(t*a*a) + F('4.4475')*(cs*P)
        + F('22.125')*(B*(F('0.024')-a)) + F('9.9675')*(B*(F('0.16')-P))
        + F('0.46')*(a*P*(P-t)) + F('0.46')*(P*P*(F('0.024')-a)))
print("E1 cert == Ex:", cert==Ex)
if cert!=Ex: print("  diff:", (Ex-cert).d)
