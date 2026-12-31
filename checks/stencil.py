"""Arithmetic of the interpolation test and the two binary calibrations.

The rational bounds hold uniformly in the degree m >= 10. Separate numerical
diagnostics exercise the signed weights, their polynomial cancellation and
the interpolation identity on representative sizes. The proof of the
whole-cone bound uses the analytic contour argument, not a frequency grid.
"""
from fractions import Fraction as Q
from math import cos, factorial, fsum, pi, sin


def exp_lower(x, terms=24):
    """Truncated positive exponential series."""
    return sum(Q(x**j, factorial(j)) for j in range(terms+1))


def degree_bounds():
    """Scaled sine and rational interpolation estimates, worst at m = 10."""
    lo, hi = Q(3141, 1000), Q(22, 7)
    assert Q("1.733")**2 > 3
    assert Q(1, 2) + 3*Q("1.733")/lo < Q("2.16")
    assert Q("1.733")*hi/12 < Q("0.454")
    for d, minimum in [(6, Q("0.523")), (2, Q("1.564"))]:
        # m sin(pi/(md)) >= pi/d - (pi/d)^3/(6m^2)
        assert lo/d - (hi/d)**3/600 > minimum
    assert hi/6 < Q("0.524")
    x = Q("1.564")
    assert x/(x**2-Q("0.524")**2) < Q("0.721")
    assert hi/(hi**2-Q("0.523")**2) > Q("0.327")
    assert Q("0.523") - Q("0.454")*(Q("0.721")-Q("0.327")/2) > Q("0.269")
    assert Q("0.269")/(80*Q("2.16")) - Q(10, 1280*13) > Q(1, 1050)

    # Bound cosh(6/5) by a positive series plus a geometric remainder.
    a = Q(6, 5)
    upper = sum(a**j/factorial(j) for j in range(0, 12, 2)) + 2*a**12/factorial(12)
    assert a**2/(13*14) < Q(1, 2) and upper < Q("1.82")
    assert Q(13, 10)*upper < 2*a and exp_lower(a) > 3
    # The remainder after the leading coefficient is at most 3 exp(-2a).
    assert exp_lower(2*a) > 3
    # Compare exponents in terms of x = 1/error >= 100000.
    assert exp_lower(16) > 42*100000
    slope = Q(13, 5500)-Q(1, 500)
    assert slope*100000 > Q(13, 5) + 32 and slope > Q(2, 100000)
    assert 10**7//1100 == 9090
    assert exp_lower(Q("2.3026")) > 10 and 8685*Q("2.3026") < 20000


def binary_and_finite():
    """Use the verified signal bounds from the b=9 and b=25 rows."""
    b, eps = Q("0.347"), Q(1, 10**6)
    assert exp_lower(2*b) > 2
    assert Q("1.415")**2 > 2
    assert Q(7, 640) - 32*eps > Q("0.0109")
    err = 42*eps+(1+Q("1.415"))*b*Q("0.016")*eps
    assert err < Q("42.014")*eps
    x = (Q("104.3")*eps-err)/Q(3, 10**11)
    assert x > 0 and x**2 > 35*10**12*b**2
    # Independent estimate at finite radiation entropy one.
    d = Q("4.4")/10**8
    assert Q("1.75")**2 > 3 and (1+Q("1.75"))*Q("0.016")*eps <= d
    assert exp_lower(9) > 8000
    assert exp_lower(9)+Q(2*9**25, factorial(25)) < 8200
    q = Q(21, 20*4000)
    mean = (Q("363.2")-42)*eps/b
    assert 9*mean - 8200*(q*q+d/2) > Q("0.0075")
    # At detector width a in (0,1.5) the scalar response can cover
    # the specified profile by inverting its increasing branch.
    assert Q(7, 320)+32*eps < Q("0.023") < Q(1, 2)*(Q(2, 3)-Q(1, 2))
    print("Nested binary comparison and finite loss > 0.0075 nats passed.")


def nodes(m):
    """Diagnostic only. Use both moment and trigonometric coordinates."""
    star = sin(pi/(6*m))
    x = [sin(j*pi/(2*m)) for j in range(m+1)]
    c = sin(pi/3)*sin(pi/(3*m))/(2*m)
    card = [(-1)**(j+1)*c/(v*v-star*star) for j, v in enumerate(x)]
    card[0] /= 2
    card[-1] /= 2
    mass = 1+fsum(map(abs, card))
    err = star - fsum(w*v for w, v in zip(card, x))
    assert mass < 2.16 and m*err > 0.269
    for degree in sorted({0, 1, 2, m//2, m-1, m}):
        target = cos(degree*pi/(3*m))
        assert abs(target-fsum(w*cos(degree*j*pi/m) for j,w in enumerate(card))) < 1e-10
    b = 1.3*m
    assert err/(80*mass) - 1/(1280*b) > 1/(1050*m)
    assert len(x)*2+1 == 2*m+3


def verify():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled")
    degree_bounds()
    for m in (10, 11, 25, 60, 90, 9090):
        nodes(m)
    print("Interpolation constants passed. Weight diagnostics at six degrees passed.")
    binary_and_finite()


if __name__ == "__main__":
    verify()
