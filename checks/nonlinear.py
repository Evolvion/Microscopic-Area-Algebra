"""Executable checks for the two nonlinear length tests.

Rational polynomials check the integrated second variation. For smooth
exterior pulses we compare the Green kernel to derivatives of the endpoint
formula, with the acceleration integrated independently. Finally integrate
the classical cross ratio directly. Floating-point comparisons test the
examples, not the operator domain or the theorems about limits.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import cos, exp, factorial, fsum, isclose, log, pi

if __package__:
    from .geodesic import evaluate, integrate, multiply, primitive
else:
    from geodesic import evaluate, integrate, multiply, primitive


def polynomial_check():
    """Compare two Volterra iterations with the squared Green kernel."""
    for a, l in [(Q(-1), Q(1)), (Q(-2, 3), Q(1, 4)), (Q(1, 3), Q(2))]:
        length = l-a
        left, right = [-a, 1], [l, -1]
        for f in [[1], [2, 1], [1, 0, 3], [3, -1, 2, 0, 1]]:
            def antiderivative(p):
                q = primitive(p)
                q[0] -= evaluate(q, a)
                return q

            M = integrate(multiply(multiply(left, right), f), a, l)/length
            inner = antiderivative(multiply(multiply(left, left), f))
            outer = multiply(multiply(right, right), f)
            P = 2*integrate(multiply(inner, outer), a, l)/length**2
            # The first iterate at y involves int_a^y (y-x)(x-a)f(x) dx.
            first = antiderivative(antiderivative(multiply(left, f)))
            second = integrate(multiply(first, multiply(right, f)), a, l)
            assert second/(2*length) - M**2/4 == -P/4
            if f == [1]:
                assert M == length**2/6 and P == length**4/90


@lru_cache(None)
def rule(n):
    """Gauss-Legendre on [-1,1], with no external dependencies."""
    def value(x):
        p, q = 1.0, x
        for k in range(2, n+1):
            p, q = q, ((2*k-1)*x*q - (k-1)*p)/k
        return q, n*(p-x*q)/(1-x*x)

    pairs = []
    for i in range(1, n+1):
        x = cos(pi*(i-.25)/(n+.5))
        for _ in range(12):
            p, d = value(x)
            x -= p/d
            if abs(p/d) < 2e-16:
                break
        p, d = value(x)
        pairs.append((x, 2/((1-x*x)*d*d)))
    assert abs(fsum(w for _, w in pairs)-2) < 1e-14
    return pairs


def nodes(a, b, n=20):
    for x, w in rule(n):
        yield (a+b)/2 + (b-a)*x/2, (b-a)*w/2


def bump(x):
    return exp(-1/(1-x*x)) if abs(x) < 1 else 0.


def pulse_check():
    g = [(2.5+.4*x, w*bump(x)) for x, w in rule(64)]
    norm = pi*fsum(w for _, w in g)

    # Hilbert transform and spatial derivatives below the support.
    def h(x, k):
        return -factorial(k)*fsum(w/(y-x)**(k+1) for y, w in g)/norm

    def acceleration(x):
        return h(x, 0)*h(x, 4)+2*h(x, 1)*h(x, 3)

    def endpoint(x):
        # Integrate b''' from -2. Changing its quadratic integration
        # polynomial does not change the second derivative of log Y.
        b = fsum(w*(x-y)**2*acceleration(y)/2 for y, w in nodes(-2, x))
        bp = fsum(w*(x-y)*acceleration(y) for y, w in nodes(-2, x))
        u, v, r = (h(x, k) for k in range(3))
        return -u, -v, u*v-b, v*v+u*r-bp

    def response(a, l):
        length = l-a
        u, v, r, s = endpoint(a)
        U, V, R, S = endpoint(l)
        first = (U-u)/length - (v+V)/2
        second = (R-r)/length - ((U-u)/length)**2 - (s-v*v+S-V*V)/2
        f = lambda x: -h(x, 3)
        M = fsum(w*(x-a)*(l-x)*f(x)/length for x, w in nodes(a, l))
        P = 2*fsum(w*z*((x-a)*(l-y)/length)**2*f(x)*f(y)
                   for y, w in nodes(a, l) for x, z in nodes(a, y))
        assert isclose(first, -M/2, rel_tol=2e-11, abs_tol=1e-16)
        assert isclose(second, -P/4, rel_tol=2e-9, abs_tol=5e-17)
        return P, P+4*M*M, f(a)*f(l)

    for a, l in [(-1., 1.), (-.75, .75), (-.5, .5), (-.8, .25)]:
        near, far = response(a, l), response(a-1, l-1)
        assert all(u > v > 0 for u, v in zip(near, far))
        if l == 1:
            print(f"Exterior pulse  sharp limit of minus the second derivative / c = {near[0]/24:.10g}.")


def rotation_check():
    """Test the translation form on lowest-weight chains.

    On a chain of lowest weight d the adjacent squared coefficient
    is (n+d)(n-d+1). Test positivity after subtracting 1/n using exact
    principal minors, independently of the adjacent-pair inequality.
    """
    for d in (2, 3, 5, 12):
        previous, current = Q(0), Q(1)
        for n in range(d, d+80):
            diag = n-Q(1, n)
            off_sq = Q((n-1+d)*(n-d), 4)
            previous, current = current, diag*current-off_sq*previous
            assert current > 0


def interlacing(n):
    """Integrate two independent bumps over |2+x-y| < 1."""
    r = 1.75
    mass = r*fsum(w*bump(x) for x, w in rule(2*n))
    for start, end in [(-r, r-3), (r-3, r-1)]:
        for x, w in nodes(start, end, n):
            for y, z in nodes(1+x, min(r, 3+x), n):
                assert abs(2+x-y) < 1
                yield x, y, w*z*bump(x/r)*bump(y/r)/mass**2


def classical_check():
    sample = list(interlacing(52))
    P = fsum(w for x, y, w in sample)
    J = fsum(w*(1-(2+x-y)**2) for x, y, w in sample)
    assert 0 < J < P < 1 and abs(P-fsum(w for x, y, w in interlacing(72))) < 5e-10

    def bracket(k, h):
        def U(x):
            return x+k*x**3

        def q(x, y):
            v, u = 1+h*(1+x), 1+h*(y-1)
            a, b, aa, bb = -h/2-v, -h/2+v, h/2-u, h/2+u
            assert a < aa < b < bb
            return (U(bb)-U(b))*(U(aa)-U(a))/((U(b)-U(a))*(U(bb)-U(aa)))

        return fsum(w*(1-2*q(x, y)) for x, y, w in sample)/4

    def estimates(k, h):
        B = bracket(k, h)
        D = (P-4*B)/(2*J*h*h)
        eps = 1.e-7
        noisy = (P-4*(B+eps))/(2*J*h*h)
        assert isclose(D-noisy, 2*eps/(J*h*h), rel_tol=1e-9)
        return D

    hs = (1/16, 1/32, 1/64)
    vacuum = [estimates(0., h) for h in hs]
    for k in (0., .1, .5, 1.):
        exact = -log((1+3*k)/(1+k))/6
        errors = []
        for h, minus in zip(hs, vacuum):
            plus = estimates(k, h)
            length = -log(16*plus*minus)/12
            errors.append(abs(length-exact))
        assert all(3.9 < x/y < 4.1 for x, y in zip(errors, errors[1:]))
        if k == .5:
            assert [float(f"{e*1e5:.3g}") for e in errors] == [5.03, 1.25, .312]
            print(f"Classical length  exact change / c = {exact:.9f}, "
                  f"errors {', '.join(f'{x:.3g}' for x in errors)}.")


def verify():
    polynomial_check()
    pulse_check()
    rotation_check()
    classical_check()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled")
    verify()
