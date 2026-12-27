"""Small rational endpoint checks in the variance lemma. No float inputs."""
from fractions import Fraction as F
from math import comb, factorial


def check(condition):
    if not condition:
        raise ArithmeticError("endpoint failed")


def A(x, upper=False):
    check(0 <= x < 1)
    # -log(1-x)
    scale = 10**25
    part = sum(x**j / j for j in range(1, 125))
    if upper:
        part += x**125 / (125*(1-x))
        return F(-((-scale*part)//1), scale)
    return F((scale*part)//1, scale)


def fall(n, k):
    v = 1
    for i in range(k):
        v *= n-i
    return v


def H(s, x, k, upper=False):
    # k-th derivative of sum x^j + (s-1)(x^(-1)-x^(s-1))A(x)
    def power(n, i):
        return fall(n, i)*x**(n-i)

    v = sum(power(n, k) for n in range(s))
    for i in range(k+1):
        b = (s-1)*comb(k, i)*(power(-1, i)-power(s-1, i))
        d = k-i
        a = factorial(d-1)/(1-x)**d if d else A(x, upper == (b >= 0))
        v += b*a
    return v


def verify():
    check((A(F('.5'), True)-2*A(F('.25')))*4 < F('.48'))
    x = F('.577')
    check(3*x*x < 1)
    check((A(x, True)-3*A(x**3)) < F('.68')*x*x)
    check(1-2*A(F('.5'), True) > -F('.387'))
    for s, y, bound in [(2, '.5', '.196'), (2, '.62', '.196'),
                        (3, '.57', '.137')]:
        z = F(y)**s
        check(s*z/(1-z)-(s+1)*A(z) < -F(bound))

    for s, a, b, p, q, k in [(2, '.50', '.60', '.53', '.20', '.48'),
                             (3, '.57', '.65', '1.66', '.97', '.68')]:
        a, b, p, q, k = map(F, (a, b, p, q, k))
        check(H(s, a, 1) > p and H(s, b, 1) > q)
        check(p-(s+1)*k*(1-(s+1)*a**s) > 0)
        check((q-p)/(b-a)+(s+1)**2*k*s*a**(s-1) > 0)
        check(H(s, b, 3, True)+k*(s+1)*fall(s+1, 3)*b**(s-2) < 0)
        if s == 3:
            check(H(s, b, 4, True)+k*(s+1)*fall(s+1, 4) < 0)


if __name__ == "__main__":
    verify()
    print("Variance lemma endpoints: PASS")
