"""Independent rational constants for the marked-column argument.

The logarithm routine uses an explicitly bounded odd series with
fractional coefficients. All inequalities use exact rationals.
"""
from pathlib import Path
from fractions import Fraction as F
import runpy

logs = runpy.run_path(str(Path(__file__).resolve().parent/"../hidden/edges.py"))["ln"]


def low(x):
    return logs(x)[0]


def high(x):
    return logs(x)[1]


def need(ok, what):
    if not ok:
        raise ArithmeticError(what)


A = F(701604297, 1735355000)
B = F(".888628")
K = B+F(".5")
a = F(".4042")
z = F(".123628")*F("1.1316")
r = F(".262")
L = F(100000)
v = F(".595")
b = F(".622")


def argument(x):
    return 1+x*x/(2*x+40)


def derivative(x):
    return r*x*(x+40)/((x+20)*(x*x+2*x+40))


def cap():
    need(A == K*a/(K-F(".000344")), "baseline")
    need(K/(1-A) > z/(1-a), "decreasing entropy coefficient")
    need(1+B-K*(F(".5")-A)/A-z/(1-a) > 0, "positive entropy coefficient")
    need(1/(1-a) >= F(".5")/a, "cost endpoints")
    need(low(23) > 3 and A < F(4, 9) and r*r < 46*(F(4, 9)-A)**2,
         "small sizes")
    need(low(32768) > F("10.39"), "first band")
    need(A > F(935723, 2314920) and r*low(argument(F(3))) > F(".01"),
         "comparison at all possible sizes")
    need(1+1/(1-2*A) > F("6.224668907"), "asymptote")
    x = F("11.1")
    y = F("10.39")
    for u in (y, F(12)):
        # Concavity of log(argument(x)) for x >= 10.
        need(A+(r*high(argument(x))+derivative(x)*(u-x))/u < F(".4301"),
             "cap near maximum")
    need(12*derivative(F(12)) < r*low(argument(F(12))), "cap decreasing")
    need(A < F(".4301") and low(2) > 0, "cap range")
    # Cubic for the enlarged moment interval, after shifting p=x+.37.
    # g(x)=18688*x^3+9427.68*x^2-18.6784*x+2.042864.
    need(18688*F("-.03")+600 > 0, "shifted cubic")
    need(F("9427.68")-600 > 0 and
         4*(F("9427.68")-600)*F("2.042864") > F("18.6784")**2,
         "shifted quadratic")
    print("PASS cap, entropy slopes and shifted distance polynomial")


def tail():
    J, H = logs(L)
    need(F("11.5") < J < H < F("11.52"), "log threshold")
    eps = 24/L**4
    need(5*L*eps < F(".0001") and eps < F("1e-8"), "tiny discrete correction")
    need(0 < z/(1-a) < F(".235") and a/(2*(1-a)) < F(".34"), "label costs")
    need((1-A)*(1+B+F(".34"))*high(2)*L < K*(L-high(2)), "lower P")
    pl, ph = F(".40428"), F(".40434")
    need(a < pl < A-1/L and A+r*H/L+5*eps < ph, "tail frequencies")
    need(1-ph > v and z*ph/a < F(".1401"), "omission and label constants")
    need(2*(1-pl)*(1-(1-eps)/(2*(1-A))) < F(".2"), "mass of marks")
    need(ph/(1-ph) < F(".68") and ph/(1-ph) < F(9, 8)*b, "diameter")
    need((4*ph**2-3*ph+1)/(2*(1-ph)**2) < b, "second moment")
    print("PASS tail inputs, distance and mass bounds")

    e, a0, a1 = F(".005"), F(".425"), F(".111")
    m0, m1 = F("2.94"), F("1.57")
    N = F(2500)
    need(a1*L/(r*H+1+e) > N and a0/(e-F(".0001")) < 90, "score scale")
    need(high(90) < 5 and 7 < low(N) < high(N) < 8, "log scale")
    need(F(5, 7)/(1+39/N) > F(".70"), "curvature")
    # lambda/A and lambda^2/A decrease.
    d = F(9, 8)
    need(1-1/N-42*8/N > 0, "quadratic coefficient")
    need(2*(1-1/N-41*8/N) > 4*64/N, "double contact at zero")
    need(d*d*(1-1/N-(2+40*(1+d))*8/N) > 2*d*8/N, "negative endpoint")
    need(40*(1/b-1) < 25 and (1+25*8/N) < 3*b*b, "positive endpoint")
    need((17*F(".32")**2-1)*low(N) > high(300), "discount at full rows")
    need((9+102)*180*24/L**2 < F(".001"), "discount error")
    need(25*(r*H+1)*(H+5)/L < F(".017"), "scaled slope")
    for c, m in [(a0, m0), (a1, m1)]:
        need(1+(c+F(".017"))/(v*b*b)+F(".003") < m, "normalizer")
        need(b*m*(1+34*b*b/F(".70")) < 40, "variance cancellation")
    print("PASS tail tests, cubic, marking errors and variance")

    u = pl/b
    c = (F(".1401")*low(v)-B*high(m0)-high(m1))/K
    small = 7*u+c
    need(small > F("3.47"), "P below alpha")
    c += u*(B*low(a0)+low(a1)/2)/K
    need(u > r/A, "slope at infinity")
    large = (u-r/A)*J + u*(1-high(A*u))-e/A+c+r*low(2)/A
    need(large > F(".039"), "P at or above alpha")
    print("PASS both tail signs, normalized margins > 3.47 and 0.039")


def examples():
    def interval(x, y):
        return A+r*low(argument(x))/y, A+r*high(argument(y))/x

    def ratio(p):
        return 1+1/(1-2*p)

    for n in [5, 6, 9, 12, 20, 100, 1000, 10000]:
        left, right = interval(n*low(10), n*high(10))
        lo, hi = ratio(left), ratio(right)
        u = int(lo*10**8)
        need(u == int(hi*10**8), "ratio display")
        line = f"10^{n}   coefficient > {u//10**8}.{u%10**8:08d}"
        if n <= 12:
            a, c = (10**n-1)/hi, (10**n-1)/lo
            need(int(c) < a < c < int(c)+1, "integer rounding")
            old = F(935723, 2314920)
            p, q = (10**n-1)/ratio(old+F(".01")/(n*low(10))), (
                10**n-1)/ratio(old+F(".01")/(n*high(10)))
            need(int(q) < p < q < int(q)+1, "previous formula")
            line += f"   D0 <= {int(c)}   Long formula <= {int(q)}"
        print(line)


if __name__ == "__main__":
    cap()
    tail()
    examples()
