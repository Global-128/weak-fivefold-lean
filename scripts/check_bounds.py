"""Certified scalar inequalities for the weak fivefold manuscript.
Run with Python 3.9 or later. No dependencies. This checks numerical bounds,
not the geometric inferences, monotonicity arguments, or case splits.
All input decimal strings are exact. Endpoints use integer directed rounding.
"""
from math import isqrt
from fractions import Fraction
Q = 10**38

def up(n, d):
    return -((-n)//d)

class I:
    def __init__(self, x, hi=None):
        if hi is not None:
            self.l, self.u = x, hi
        elif isinstance(x, I):
            self.l, self.u = x.l, x.u
        else:
            if not isinstance(x, (int, str, Fraction)):
                raise TypeError("Use exact integers or decimal strings.")
            r = Fraction(x)*Q
            self.l, self.u = r.numerator//r.denominator, up(r.numerator,r.denominator)
    def __neg__(self):
        return I(-self.u,-self.l)
    def __add__(self, x):
        x=I(x)
        return I(self.l+x.l,self.u+x.u)
    __radd__=__add__
    def __sub__(self, x): return self+(-I(x))
    def __rsub__(self, x): return I(x)+(-self)
    def __mul__(self, x):
        x=I(x)
        p=[a*b for a in (self.l,self.u) for b in (x.l,x.u)]
        return I(min(p)//Q,up(max(p),Q))
    __rmul__=__mul__
    def __truediv__(self,x):
        x=I(x)
        if x.l<=0: raise ValueError("denominator not positive")
        return self*I(Q**2//x.u,up(Q**2,x.l))
    def __rtruediv__(self,x): return I(x)/self
    def __pow__(self,n):
        if n!=2: raise ValueError
        return self*self

def root(x):
    x=I(x)
    m=isqrt(Q*x.u)
    return I(isqrt(Q*x.l),m+int(m*m<Q*x.u))

checks=[]
def lt(key, a, b):
    d=I(b)-I(a)
    if d.l<=0: raise ArithmeticError((key,d.l,d.u))
    checks.append((key,d.l))
def between(key, low, x, high):
    lt(key+' low',low,x)
    lt(key+' high',x,high)

u=(root(5)-1)/4
c=(1+root(5))/4
s=root(1-u**2)
k=root(2-2*u)
B=1/k
H=root(1-B**2)
phi=2*c
r=s
i=root(3)*(3+root(5))/12
def F(t): return i+root(I(t)**2-I(1)/3)

between("A chord",1,k,"1.176")
lt("A coverage",k,root(I(3)/2))
lt("A hemisphere",I(1)/2,B**2*c)
lt("A pole side",4*H**2,"1.12")
lt("A pole conflict",".56",I(".809")*I(".85")**2)
lt("A initial radius",I(".692")/(I(".809")*".85"),"1.007")
lt("A axial coordinate",I(".38")**2,2*I(".809")*I(".85")**2-I("1.007")**2)
lt("A first height",(I(".692")-I(".809")*I(".85")**2)/".38",".29")
lt("A first radius",".955",root(1-I(".29")**2))
lt("A improved height",(I(".692")-I(".809")*".955"*".85")/".38",".1")
lt("A low ring",I(".692")/(I(".809")*".994"),".865")
lt("A short shell",I("1.02")**2/2,I(".809")*".994"*".85"-I(".102"))
lt("A middle ring lower radius",".994",root(1-I(".1")**2))
lt("A scale bound","1.16",k*".994")
lt("A neighboring ring",k*".865","1.018")
lt("B center rings",I(".1062")**2+2*I(".895")**2-2*I(".809")*I(".894")**2,I(".57")**2)
lt("B inradius",".7557",i)
lt("B square root",".8164",root(I(2)/3))
lt("B F(1)","1.5721",F(1))
lt("B iterated square",I("1.4613")**2,I("1.5721")**2-I(1)/3)
lt("B F(F(1))","2.217",F(F(1)))
lt("B separated centers",I(".57")*3,"2.217")
between("B projection",u,I(1)/3,H)
lt("B r2",r**2,".905")
lt("B r",r,".952")
lt("B linear radius",2+I(".905"),I("1.705")**2)
lt("B slope",I(2)/3*".952","1.024")
lt("B projection endpoint",I(2)/3*".952"*"1.705",I("2.217")**2-I("1.705")**2-I(".905"))
lt("B golden ratio",phi,"1.619")
lt("B final separation",I("1.176")*I("2.324"),I("1.619")+"1.217")

lt("C low ring",I(1)/2,I(".947")*".866"*".809"-I(".16"))
lt("C short link",I(".18")**2+I(".082")**2+2*I(".948")**2*(1-I(".809")),I(".64")**2)
lt("C equator match",1+I("1.176")**2-2*I(".809")*".866",1)
lt("C and G delta",I(".691")/I("1.309"),".528")
lt("C and G sine",".849",root(1-I(".528")**2))
lt("C projection",1-2*I(".309")+I(".25"),I(".849")**2*(1-I(".309")**2))
lt("C negative root",root(1-2*u),".619")
lt("C and G final sign",root(1-2*u)*H,B)

R0=2/(root(3)*k)
lt("D horizontal",".9818",R0)
lt("D chord",I("1.176")*".9818","1.1546")
lt("D vertical from horizontal",1-I(".9818")**2,I(".19")**2)
lt("D vertical",root(1-R0**2),".19")
lt("D cone",I(".27")*".73",B**2-H)
lt("D radial cutoff",I(".25"),I(".9")**2-H/B*".9")
lt("D radial spread",I(".9")-B,".05")
lt("D opposite projection",H*c,B**2-I(".25"))
lt("D partner",I(".46")**2+I(".05")**2+2*I(".9")**2*(1-c),1)
lt("D scalar bound","1.58",I(".981")*B/H)
lt("D discriminant",I("1.77")**2,4*I("1.08")**2*B**2)
lt("E midpoint rotation",k*(1-u),1)
lt("E pole rings",(1-2/root(5))**2+I(8)/5*(1-c),I(4)/5)

between("F cosine",".309",u,".310")
between("F squared sine",".900",s**2,".905")
lt("F large c",I(".382")**2+I(".6")*".905",".69")
for t in [I(0), I(".4"), I(".7")]:
    A=2*(u*(1-u)+t*s**2)-1
    Y=(1-u)*t-u
    if t.u<=I(".4").u:
        between("F first interval A","-.60",A,".60")
        between("F first interval B","-.31",Y,".31")
    if t.l>=I(".4").l:
        between("F second interval A",0,A,".71")
        between("F second interval B","-.19",Y,".19")
lt("F zero B",".4",u/(1-u))
lt("F first interval",I(".60")**2+I("2.8")*I(".31")**2,".69")
lt("F second interval",I(".71")**2+I("3.4")*I(".19")**2,".69")
lt("F distinct midpoints",".69",1-I(".618")/2)
lt("F azimuth",2*(1-c),".382")
lt("G heights",".5",I(".957")*".85"*".809"-I(".29")*".527")
lt("G equator gap",I(".78")**2,".618")
lt("G equator radius",I(".866")**2,I("1.175")**2-I(".7")**2)
lt("G equator match",1+k**2-2*I(".809")*".866",1)
lt("G equator chord",k**2-1,".618")
lt("G denominator",H/(1+B),".285")
lt("G linear coefficient",".24",I(".5")-I(".849")*".285")
lt("G transverse radius",".7236",B**2)
for w in [I(".309"),I(".5")]:
    lt("G small height",2-2*w-I(".7236"),I(".849")**2*(1-w**2)+2*I(".849")*".85"*".0048"+I(".0048")**2)
for w in [I(".32"),I(".5")]:
    lt("G projection",2-2*w-I(".7236"),I(".849")**2*(1-w**2))
lt("G P lower",".945",root(1-I(".32")**2))
lt("G projection one",".80",I(".849")*".945")
lt("G projection two",I(".04")*"1.382"-I(".80"),"-.74")
for p in [I(".4"),I(1)]:
    lt("G partner upper",I(".382")+p**2,2*p*".74")
lt("G height contradiction",I(".44")**2+I(".382"),1)
lt("G axial length",2*H,"1.054")
lt("G axial radius",I("1.054")/k,".9")
lt("G axial height",".43",root(1-I(".9")**2))
lt("G axial separation",1+I("1.054")**2-2*(I(".30")*".43"+I(".809")*I(".85")**2),I(".86")**2)
lt("G negative sign",".382",I(".58")**2+2*I(".29")*".58")

print("PASS:",len(checks),"strict comparisons. Integer scale = 10^38.")
for key,margin in checks:
    # This string is a lower bound, rounded down, not a floating estimate.
    print(key, "  gap >=",str(margin//Q)+"."+str(margin%Q).zfill(38)[:12])
