from fractions import Fraction as F
# quadratic forms in (b,G,H) as dict of monomials: 'b2','G2','H2','bG','bH','GH'
Z=lambda:{'b2':F(0),'G2':F(0),'H2':F(0),'bG':F(0),'bH':F(0),'GH':F(0)}
def add(*ps):
    r=Z()
    for p in ps:
        for k in r: r[k]+=p.get(k,F(0))
    return r
def scal(c,p): return {k:F(c)*p[k] for k in p}
def sq(cb,cg,ch):  # (cb*b+cg*G+ch*H)^2
    cb,cg,ch=F(cb),F(cg),F(ch)
    return {'b2':cb*cb,'G2':cg*cg,'H2':ch*ch,'bG':2*cb*cg,'bH':2*cb*ch,'GH':2*cg*ch}
D=lambda s:{k:F(s[k]) for k in s}

f=F
# B2 exact
B2={'b2':f(-37,4),'G2':f(169,12),'H2':f(123,4),'bG':f(0),'bH':f(0),'GH':f(0)}
# B1 exact
B1={'b2':f(203,8),'G2':f(6),'H2':f(-403425,100000),'bG':f(0),'bH':f(0),'GH':f(-24625,10000)}
# verify B1 constants
assert f(203,8)==f('25.375'); assert f('2.4625')==f(197,3)*f('0.0375'); assert f('4.03425')==f(99,2)*f('0.0815')
# B0 exact, build from contributions
Mc = f('19.375')*f('0.6056')   # =11.7335
betaE = {'b2':f(2),'G2':f('0.6'),'H2':f('0.6')}  # -betaE >= -(2b2+0.6G2+0.6H2)
# 12*I1 lower
c5=f('5.197'); 
I1a={'b2':f('0.6'),'G2':f('0.5169'),'bG':f('-0.098')}
# minus 0.00792*(b+5.197G)^2
I1b=scal(f('-0.00792'), sq(1,c5,0))
I1=add(I1a,I1b); I1_12=scal(12,I1)
# 12*I2 lower: -0.0973*(b+5.197G)*H -> expand, times12
# (b+5.197G)*H = bH + 5.197 GH
I2_12={'bH':f(-12)*f('0.0973'),'GH':f(-12)*f('0.0973')*c5}
J25 = {'GH': f(25)*f('-0.0341')}      # 25 J'
J5p = {'H2': f('12.5')*f('-0.074')}   # 25/2 J5'
J6  = {'GH': f(6)*f('-0.0375')}       # 6 J
m3  = {'b2':f(-3),'G2':f(-3)}         # -3(b2+G2)
Scoef = f('0.13')+f(23,4)*f('2.5279')
mS  = {'b2':-Scoef,'G2':-Scoef,'H2':-Scoef}
Mconst={'b2':-Mc}
negbetaE={'b2':-betaE['b2'],'G2':-betaE['G2'],'H2':-betaE['H2']}
B0=add(Mconst,negbetaE,I1_12,I2_12,J25,J5p,J6,m3,mS)
print("B0 exact:",{k:float(B0[k]) for k in B0})
print("  cmp plan: b2 -24.293965, G2 -14.62955, H2 -16.190425, bG -2.16385, bH -1.1676, GH -7.14552")

# N0 = B2+B1+B0, N1 = 2B2+B1
N0=add(B2,B1,B0); N1=add(scal(2,B2),B1)
print("N1:",{k:float(N1[k]) for k in N1})
print("N0:",{k:float(N0[k]) for k in N0})
# check N1 >= 0 via one square 1.23125(G-H)^2
leftN1=add(N1, scal(f('-1.23125'), sq(0,1,-1)))
print("N1 leftover (after 1.23125(G-H)^2):",{k:float(leftN1[k]) for k in leftN1}, "all>=0:", all(leftN1[k]>=0 for k in leftN1))

# X = (3.276 G + 9.896 H)^2
X=sq(0,f('3.276'),f('9.896'))
# P0 = N0 + 10 b^2
P0=add(N0,{'b2':f(10)})
# try squares 1.83(b-0.6G-0.33H)^2 + 4.79(G-1.08H)^2
P0rem=add(P0, scal(f('-1.83'),sq(1,f('-0.6'),f('-0.33'))), scal(f('-4.79'),sq(0,1,f('-1.08'))))
print("\nP0 rem:",{k:float(P0rem[k]) for k in P0rem}, "all>=0:",all(P0rem[k]>=0 for k in P0rem))
# P1 = N0 + 0.0368 N1 + 10 b^2 - (1.6/36) X
P1=add(N0, scal(f('0.0368'),N1), {'b2':f(10)}, scal(f(-16,360),X))
P1rem=add(P1, scal(f('-2.08'),sq(1,f('-0.53'),f('-0.29'))), scal(f('-5.64'),sq(0,1,f('-1.18'))))
print("P1 rem:",{k:float(P1rem[k]) for k in P1rem}, "all>=0:",all(P1rem[k]>=0 for k in P1rem))
