from fractions import Fraction as F
# per i: c = (0.6+tau*(1/x-1))^2 * x, x in (0.16,1.84), v=1/x in (1/1.84, 6.25)
# bounds to verify for each tau:
for tau,dmax,name in [(F('0.03'),F('0.1176'),'tau=.03'),(F('0.0475'),F('0.08'),'tau=.0475 d<.08')]:
    alpha=F(6,10)-tau
    # lower: c >= alpha^2*0.16 + 2*tau*alpha  (drop tau^2 v >=0, x>=0.16)
    low = alpha*alpha*F('0.16') + 2*tau*alpha
    # upper: c <= alpha^2 x + 2 tau alpha + tau^2 (2-x)/0.2944 ; linear in x, eval at worst end
    # coeff of x: alpha^2 - tau^2/0.2944
    cx = alpha*alpha - tau*tau/F('0.2944')
    # c_upper(x) = cx*x + 2 tau alpha + tau^2*2/0.2944 ; if cx>0 max at x->1.84 else x->0.16
    def cup(x): return cx*x + 2*tau*alpha + tau*tau*2/F('0.2944')
    up = max(cup(F('1.84')), cup(F('0.16')))
    print(name, "alpha",float(alpha))
    print("  c_low =",float(low),">=0.086:",low>=F('0.086'))
    print("  c_up  =",float(up), "<=0.6326:",up<=F('0.6326'), " cx>0:",cx>0)
    # (c-0.36)^2 <= 0.1296 (x-1)^2 : need 0<=alpha^2-tau^2 v<=0.36 ; worst v=6.25 (min) and v=1/1.84(max)
    amt_min = alpha*alpha - tau*tau*F('6.25')   # v max =6.25
    amt_max = alpha*alpha - tau*tau*F(1)/F('1.84')  # v min
    print("  alpha^2-tau^2 v in [",float(amt_min),",",float(amt_max),"] subset [0,0.36]:", amt_min>=0 and amt_max<=F('0.36'))
    # sum (c-0.36)^2 <= 0.1296*7d <=0.1296*7*dmax
    s_cm = F('0.1296')*7*dmax
    print("  sum(c-.36)^2 max =",float(s_cm),"<=0.10669:", s_cm<=F('0.10669'))
    # sum c = 2.52 + tau^2 sum (1-x)^2 v ; <= 2.52 + tau^2*6.25*7d
    extra = tau*tau*F('6.25')*7*dmax
    print("  sum c <= ",float(F('2.52')+extra),"<=2.5279:", F('2.52')+extra<=F('2.5279'))
