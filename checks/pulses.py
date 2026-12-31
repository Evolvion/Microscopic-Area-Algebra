"""Checks for the cost of matching all exterior pulses.

Only the standard library is needed. The Virasoro calculation uses
vacuum modes directly, independently of the conformal block expansion.
The angular moments and the Taylor coefficients of the radial kernel
are checked with rational arithmetic before any numerical evaluation.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, fsum, pi, sqrt

if __package__:
    from .nonlinear import bump, nodes, rule
else:
    from nonlinear import bump, nodes, rule


def parameters(h):
    """Jacobi weight, then the relative correction to the squared norm."""
    eigen = h*(h-1)
    denom = eigen*(eigen-2)*(eigen-6)
    return Q(96*(2*h-1), denom), Q(288*(eigen-1), denom)


def tail(h):
    return Q(24, (h-3)*(h-2)*(h-1)*h)


def vacuum_gram(h, c):
    """Compare the projected norms at rotation weight h.

    A pair (a,b) means L_{-a} L_{-b} Omega. The recurrence for d kills
    the L_1 image after removal of the single stress. Gram entries are
    obtained by commuting L_b L_a past L_{-i} L_{-j}.
    """
    def k(n):
        return c*Q(n**3-n, 12)

    def gram(a, i):
        b, j = h-a, h-i
        t = a-i
        triple = (b-t)*k(j) if t <= 0 else (t+j)*k(b)
        pair = (a+i)*triple
        if a == i:
            pair += k(a)*k(b)
        if a == j:
            pair += k(a)*k(b)
        elif a < j:
            pair += (a+j)*(b+i)*k(j-a)
        return pair

    d = {2: Q(1)}
    for a in range(2, h-2):
        d[a+1] = -d[a]*Q(h-a+1, a+2)
    assert all(d[a] == d[h-a] for a in d)
    gaussian = 2*sum(v*v*k(a)*k(h-a) for a, v in d.items())
    linear = sum(v*(h+a)*k(h-a) for a, v in d.items())
    full = sum(v*u*gram(a, i) for a, v in d.items() for i, u in d.items())
    return (full-linear**2/k(h))/gaussian


def coefficient(c, cutoff=30):
    """Rational enclosure. The relative correction decreases with h."""
    partial = sum(m/(1+r/c) for m, r in
                  (parameters(h) for h in range(4, cutoff, 2)))
    _, bound = parameters(cutoff)
    return partial+tail(cutoff)/(1+bound/c), partial+tail(cutoff)


def charge_check():
    """Check the exact first moment and the improved analytic bounds."""
    def edge(h):
        u = [152, -216, 216, -152]
        v = [48, 144, -144, 336]
        return sum(Q(u[j], h-j)+Q(v[j], (h-j)**2) for j in range(4))

    H = 82
    assert edge(4) == 241
    partial = 0
    for h in range(4, H, 2):
        mass, r = parameters(h)
        alternating = 288*(Q(1, (h-2)**2)-Q(1, (h-3)**2))
        assert mass*r == edge(h)-edge(h+2)+alternating
        partial += mass*r
    # The omitted moment is bounded by the mass of the tail
    # times its largest ratio. No evaluation of the Basel sum is
    # used in this independent enclosure of the first moment.
    bound = partial+tail(H)*parameters(H)[1]
    pi_lo = Q("3.14159265358979323846")
    pi_hi = pi_lo+Q(1, 10**20)
    assert partial < 241-24*pi_hi**2 < 241-24*pi_lo**2 < bound
    assert bound-partial < Q(1, 10**11)
    for c in (1, 2, 10, 100, 1000):
        lo, hi = coefficient(c, H)
        assert c/(c+partial) < lo < hi < 1-bound/(c+Q(22, 5))
    print(f"First angular moment = 241 - 24 pi^2, about {float(partial):.9f}.")


def mode_check():
    for h in range(4, 33, 2):
        mass, r = parameters(h)
        assert mass == tail(h)-tail(h+2) > 0
        assert 0 < parameters(h+2)[1] < r <= Q(22, 5)
        for c in (1, Q(3, 2), 24):
            assert vacuum_gram(h, c) == 1+r/c, (h, c)
    for c in (1, 10, 100, 1000):
        lo, hi = coefficient(c, 82)
        assert Q(5*c, 5*c+22) < lo < hi < 1 and hi-lo < Q(1, 10**10)
        assert f"{float(lo):.8f}" == f"{float(hi):.8f}"
        print(f"Two-stress correction  c = {c:4d}, rounded value {float(lo):.8f}.")


def beta(i, j):
    return Q(factorial(i)*factorial(j), factorial(i+j+1))


@lru_cache(None)
def kernel_moment(i, j):
    """Integral of x^i y^j G(x,y)^2 on the unit square [-1,1]^2."""
    def triangle(i, j):
        # x=2u-1, y=1-2v on u+v<1. G^2 dx dy=16 u^2 v^2 du dv.
        return 16*sum(comb(i, k)*2**k*(-1)**(i-k)*comb(j, l)*(-2)**l *
                      Q(factorial(k+2)*factorial(l+2), factorial(k+l+6))
                      for k in range(i+1) for l in range(j+1))
    return triangle(i, j)+triangle(j, i)


def angular_check():
    for n in range(0, 15, 2):
        h = n+4
        poly = [(-1)**(n-k)*comb(n+3, k)*comb(n+3, n-k) for k in range(n+1)]

        def moment(i, j):
            return sum(v*beta(i+k, j+n-k) for k, v in enumerate(poly))

        mass = moment(2, 2)
        norm = sum(v*moment(3+k, 3+n-k) for k, v in enumerate(poly))
        assert mass == Q(4, h*(h+1)*(h+2))
        assert 6*mass**2/norm == parameters(h)[0]
        # Compare projections of the actual kernel to the regular
        # Bessel solution, including its absolute normalization.
        expected = (-1)**(n//2)*4*mass*Q(2**h*factorial(h), factorial(2*h))
        for degree in range(0, n+9, 2):
            value = (-1)**(degree//2)*sum(
                kernel_moment(i, degree-i)*moment(i+3, degree-i+3) /
                (factorial(i)*factorial(degree-i)) for i in range(degree+1))
            if degree < n:
                assert value == 0
            else:
                assert value == expected, (h, degree)
                j = (degree-n)//2+1
                expected /= -2*j*(2*h+2*j-1)


def point_check():
    """Enclose the projection distance at R=5/2 with rational arithmetic.

    Drop the cubic Taylor polynomial, then bound the uniform remainder
    by a geometric series. Orthogonal projection is contractive, so an
    error E in sup norm moves the squared distance by at most
    4 E * sum(abs(coefficients)) + 2 E^2 on this interval.
    """
    R, N = Q(5, 2), 64
    p = [Q(0)]*4 + [R**(4-k)*comb(k+3, 3)/840 for k in range(4, N)]

    def inner(a, b):
        return sum(x*y*Q(2, i+j+1) for i, x in enumerate(a)
                   for j, y in enumerate(b) if (i+j) % 2 == 0)

    legendre = [[1], [0, 1], [Q(-1, 2), 0, Q(3, 2)],
                [0, Q(-3, 2), 0, Q(5, 2)]]
    distance = inner(p, p) - sum(inner(p, f)**2/inner(f, f) for f in legendre)
    remainder = R**(4-N)*comb(N+3, 3)/840 / (1-Q(N+4, N+1)/R)
    delta = 4*remainder*sum(p)+2*remainder**2
    assert 0 < delta < distance/10**15
    scale = Q(288**2, 135**2*161280)/(1-R**-2)**8
    pi_lo = Q("3.14159265358979323846")
    pi_hi = pi_lo + Q(1, 10**20)
    low = scale*pi_lo/(distance+delta)
    high = scale*pi_hi/(distance-delta)
    assert Q("5.07260946588646") < low < high < Q("5.07260946588647")
    print(f"Point-pulse constant at R=5/2 is {float(low):.10f}.")


def derivative_check():
    """Check the diagonal calculation before numerical integration.

    Leibniz coefficients after inversion cancel in every degree below
    the leading one. The second comparison tests the exterior formula
    against applying the polynomial to two inverse fourth powers.
    """
    for n in range(0, 17, 2):
        a = [(-1)**(n-j)*comb(n+3, j)*comb(n+3, n-j) for j in range(n+1)]

        def chart(j, k):
            return (-1)**(j-k)*comb(j, k)*factorial(j+3)//factorial(k+3)

        for k in range(n+1):
            for l in range(n+1-k):
                actual = sum(a[j]*chart(j, k)*chart(n-j, l) for j in range(k, n-l+1))
                assert actual == (a[k] if k+l == n else 0)

        for b, d in [(Q(3, 5), Q(4, 9)), (Q(1, 2), Q(1, 2))]:
            value = sum(a[j]*factorial(j+3)*factorial(n-j+3)*b**j*d**(n-j)
                        for j in range(n+1))
            assert value == Q(factorial(n+3)**2, factorial(n))*(b-d)**n


def smooth_cost(points, nx, orders, nmax):
    """Compute A_g and rho_g using the projected Legendre coefficients.

    The masses of the quadrature rule for g may be rescaled together.
    Keep the interval quadrature independent of the exterior rule.
    This is numerical evidence, not an enclosure of the integrals.
    """
    mass = fsum(w for _, w in points)
    points = [(y, w/mass) for y, w in points]

    def f(x):
        return 6/pi*fsum(w/(y-x)**4 for y, w in points)

    target = 2*fsum(w*(1-x)**2/4*f(x)*fsum(
        v*(1+t)**2*f(t) for t, v in nodes(-1, x, nx)) for x, w in rule(nx))
    # Evaluate all even powers at once. Positivity avoids cancellation
    # among the many derivatives in the angular polynomial.
    pairs = [(y, z, w*v, (y-z)**2) for y, w in points for z, v in points]
    moments = []
    for x, w in rule(nx):
        items = [0.]*(1+nmax//2)
        for y, z, b, sq in pairs:
            r = 1/((y-x)*(z-x))
            value, multiplier = b*r**4, sq*r*r
            for i in range(len(items)):
                items[i] += value
                value *= multiplier
        moments.append((x, w, items))

    def coefficients(x, w, items, n):
        h = n+4
        norm = (h-3)*(h-2)*(h-1)/((2*h-1)*h*(h+1)*(h+2))
        scale = factorial(n+3)**2/(pi**2*factorial(n)*sqrt(norm))
        value = w*items[n//2]*scale*(1-x**2)**h
        # Jacobi polynomials with equal parameters h,h.
        previous, current = 0, 1
        for k in range(orders):
            yield value*current
            v = k+h+1
            new = ((2*v-1)*v*x*current-(v-1)*v*previous)/((k+1)*(k+2*h+1))
            previous, current = current, new

    total = excess = 0
    for n in range(0, nmax+1, 2):
        h = n+4
        rows = [coefficients(x, w, items, n) for x, w, items in moments]
        distance = fsum((2*(k+h)+1)/2 *
                        (fsum(col)*factorial(k)/(2**h*factorial(k+h)))**2
                        for k, col in enumerate(zip(*rows)))
        total += distance
        excess += float(parameters(h)[1])*distance
    return pi*target**2/(8*total), excess/total


def smooth_check():
    # The zero-width case has a separate rational projection calculation.
    a, r = smooth_cost([(2.5, 1.)], 32, 18, 8)
    assert abs(a-5.072609465886466) < 1e-12 and abs(r-4.4) < 1e-14

    def example(ny, nx, orders, nmax):
        return smooth_cost([(2.6+.5*y, w*bump(y)) for y, w in rule(ny)],
                           nx, orders, nmax)

    lo = example(38, 32, 14, 12)
    hi = example(64, 46, 16, 14)
    assert max(abs(x-y) for x, y in zip(lo, hi)) < 3e-9
    a, r = hi
    assert 5.07898 < a < 5.07900 and 4.39996 < r < 4.39998
    print(f"Smooth exterior pulse, numerical A = {a:.8f}, rho = {r:.8f}.")


def distant_check():
    # Green kernel for the constant profile and the clamped polynomial.
    assert kernel_moment(0, 0) == Q(8, 45)
    p = [Q((-1)**k*comb(4, k), factorial(8)) for k in range(5)]
    integral = sum(2*v/(2*k+1) for k, v in enumerate(p))
    assert integral == Q(2, 99225)
    assert Q(288**2, 135**2*161280)/integral == Q(7, 5)


def verify():
    mode_check()
    charge_check()
    angular_check()
    derivative_check()
    point_check()
    smooth_check()
    distant_check()
    print("Virasoro norms, angular weights, Bessel coefficients and distant pulse passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled")
    verify()
