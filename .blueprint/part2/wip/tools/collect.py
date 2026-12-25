from fractions import Fraction as Fr
import random
random.seed(1)
def R(): return Fr(random.randint(1,50),random.randint(1,20))
for _ in range(5):
    t,G,H,L0,J,Lc,Dm,Dmp,DF,E1,C,cD,cE,CZ,Vc,ka,si,be,mu,B,q2,U,th,X,V1,R0,N0,D2,W2,PP,P1,Q,pw,w2,kd,PE,Y3,Y4,S1,S3,S4,S5,F,gD,Sf,jV,jZ,rO,pc,mB=[R() for _ in range(50)]
    d=lambda s:Fr(s)
    W=d('52.5')*L0+16*G+d('5.4'); DH=d('26.25')*L0+J; D0=G/C-E1-be*cD
    Q2=d('2.4')-10*H+8*G+J+L0*(d('36.25')+Fr(100,18)-5*X/3)-Fr(4,11)*(1-th)*(9+8*G+J+L0*(d('36.25')+Fr(125,180)))-(d('1.2')*G+4*J/9-5*L0/9+Fr(14,9)*(Dm-Dmp))*th
    mcB=(-24*H-d('1.8')-6*G+d('61.25')*L0)*B+mB-Lc*B
    n2=t*q2; M2=Fr(4,11)*(n2-th*n2); P0=t*(q2+U); p2=B+P0; dm=P1-2*gD+F; f1=mu**2*B+2*mu*pw+w2
    twz=t*rO+S4
    S6t=t*S1+L0*PE+(8*G+J)*S3+H*S4-(((-24*H-d('1.8')+8*G+J+d('61.25')*L0)*B-35*L0*F)+((-10*H+d('2.4')+8*G+J+L0*(d('36.25')+Fr(100,18)))*n2-(9+8*G+J+L0*(d('36.25')+Fr(125,180)))*M2-5*L0*D2)-(W+2*J)*N0)-t*S5
    LHS=mcB-ka*(t*R0)*B-si*B-be*cE*B-t*pc-(Vc+be*cE+CZ)*(t*(q2+U))+Q2*(t*q2)-21*G*V1*(t*U)+t*S5+S6t+H*(t*rO)
    RHS=G*(t*kd)+H*twz+t*S1+L0*Y3+J*Y4-be*cD*PP-be*cE*p2+mB-Lc*jV-jZ+Sf
    sl=[G*(t*kd-(Q+8*S3-14*f1)),L0*(Y3-(PE-d('26.25')*PP)),J*(Y4-(S3-B+2*N0-W2-dm-(PP-P1))),14*G*B*(1-mu**2),G*(t*(d('1.2')*th*q2+21*V1*U)-14*w2),(G/C-E1)*(C*Q-PP),
     Fr(5,3)*L0*X*n2+(Fr(4,9)*J-Fr(5,9)*L0)*(th*n2)+Fr(14,9)*(Dm-Dmp)*(th*n2)+Dmp*dm-(5*L0*D2+J*(W2+dm)),
     (Sf-35*L0*F-Dmp*F+2*Dmp*gD)+(DF-d('26.25')*L0-Dmp)*P1+CZ*P0, t*pc-((DF-D0)*P1+(DH-D0)*(PP-P1)),
     ka*(t*R0)*B+E1*(C*Q)+si*B+Vc*P0-(Lc*(jV-B)+28*G*mu*pw+W*N0+jZ)]
    print(float(RHS-LHS-sum(sl)))
