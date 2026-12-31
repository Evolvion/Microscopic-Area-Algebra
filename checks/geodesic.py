"""Independent checks for the radial resolution of geodesic length.

Piecewise polynomials supported strictly inside the unit interval test
the transform and the endpoint formula. Their finite regularity suffices
for these integral identities. A separate cosine expansion checks the
normalization against the Fourier transform of the sharp interval lapse.
"""
from fractions import Fraction as Q
from math import cos, fsum, pi, sin

if __package__:
    from .energy import multiply
else:
    from energy import multiply


def evaluate(p, x):
    y = Q(0)
    for a in reversed(p):
        y = x*y + a
    return y


def primitive(p):
    return [Q(0)] + [c/Q(i+1) for i, c in enumerate(p)]


def integrate(p, a, b):
    q = primitive(p)
    return evaluate(q, b)-evaluate(q, a)


def weight(a, b, power=3):
    """Return j with w(v) = v j(v) of total mass one on (a,b)."""
    j = [Q(1)]
    for _ in range(power):
        j = multiply(j, multiply([-a, 1], [b, -1]))
    mass = integrate([0]+j, a, b)
    return a, b, [v/mass for v in j]


def piece(profile, x):
    """Polynomials for w and F'' on the subinterval containing x."""
    a, b, j = profile
    if x < a:
        return [Q(0)], [-integrate(j, a, b)]
    if x > b:
        return [Q(0)], [Q(0)]
    w = [Q(0)] + j
    u = primitive(j)
    u[0] -= evaluate(u, b)
    return w, [v+k for v, k in zip(w, u)]


def segments(*profiles):
    ends = sorted({Q(0), Q(1), *(x for f in profiles for x in f[:2])})
    return zip(ends, ends[1:])


def pairing(f, g):
    direct = energy = Q(0)
    for a, b in segments(f, g):
        w, d = piece(f, (a+b)/2)
        v, h = piece(g, (a+b)/2)
        direct += integrate(multiply(w, v), a, b)
        energy += integrate(multiply(d, h), a, b)
    assert direct == energy
    return energy


def variations(profile):
    # For the displacement u^n, the chord variation minus the two
    # endpoint terms is (1-n) v^(n-1) for odd n, zero for even n.
    a, b, j = profile
    for n in range(1, 18, 2):
        chord = (1-n)*integrate([0]*n+j, a, b)
        hprime = [0]*(n-1)+[n]
        curvature = sum(integrate(multiply(piece(profile, (x+y)/2)[1], hprime), x, y)
                        for x, y in segments(profile))
        assert chord == -curvature


def affine(p, slope, shift):
    """Polynomial p(slope*x+shift) by Horner's rule."""
    out = [p[-1]]
    for c in reversed(p[:-1]):
        out = multiply(out, [shift, slope])
        out[0] += c
    return out


def third_norm(profile):
    """Squared third energy norm, in units of pi*c/3."""
    a, b, _ = profile
    curvature = piece(profile, (a+b)/2)[1]
    d = [i*c for i, c in enumerate(curvature) if i]
    return integrate(multiply(d, d), a, b)


def translated(f, g, t):
    """Half the full-line integral of F''_f(x) F'_g(x+t).

    This evaluates C(t)/(pi*c/3) directly in position space without
    using the expansion in time. Split at every shifted breakpoint.
    """
    def ends(profile):
        a, b, _ = profile
        return [-b, -a, Q(0), a, b]
    points = sorted(set(ends(f) + [z-t for z in ends(g)]))
    total = Q(0)
    for x, y in zip(points, points[1:]):
        z = (x+y)/2
        d = piece(f, abs(z))[1]
        if z < 0:
            d = affine(d, -1, 0)
        # F'_g(u) = -u times the integral of j from |u| to infinity.
        a, b, j = g
        if abs(z+t) >= b:
            continue
        j_int = primitive(j) if abs(z+t) > a else [evaluate(primitive(j), a)]
        j_int[0] -= evaluate(primitive(j), b)
        sign = 1 if z+t > 0 else -1
        g_prime = multiply([t, 1], affine(j_int, sign, sign*t))
        total += integrate(multiply(d, g_prime), x, y)
    return total/2


def crossing(f, g, t):
    """Mass of interlacing pairs and their bracket divided by pi*c/3.

    At fixed v the second radius satisfies |v-t| < u < v+t.
    Integrate the weight and both terms of the kernel as rational
    polynomials. This calculation never uses the averaged lapses.
    """
    assert t > 0
    a, b, j = f
    d, e, k = g
    knots = {t, d-t, e-t, t-d, t+d, t-e, t+e}
    cuts = sorted({a, b} | {v for v in knots if a < v < b})
    mass = bracket = Q(0)
    for left, right in zip(cuts, cuts[1:]):
        v = (left+right)/2
        if max(d, abs(v-t)) >= min(e, v+t):
            continue
        lower = (0, d) if abs(v-t) < d else ((1, -t) if v > t else (-1, t))
        upper = (0, e) if v+t > e else (1, t)

        def rectangle(outer, inner):
            q = primitive(inner)
            return (integrate(multiply(outer, affine(q, *upper)), left, right) -
                    integrate(multiply(outer, affine(q, *lower)), left, right))

        mass += rectangle([0]+j, [0]+k)
        bracket += (rectangle(multiply([-t*t, 0, 1], j), k) +
                    rectangle(j, [0, 0]+k))/4
    assert 0 <= mass <= 1 and 2*abs(bracket) <= mass
    return mass, bracket


def nested_pair():
    """Strictly nested example, all commutator values in units of pi*c/3."""
    a, b = Q(1, 2), Q(7, 8)
    s, t = Q(9, 10), Q(1, 20)
    assert 0 < t < 1-s
    f = weight(a, b)
    g = weight(a*s, b*s)
    K = pairing(f, g)
    A, B = third_norm(f), third_norm(g)
    assert Q(3393764, 10**6) < K < Q(3393765, 10**6)
    assert K > Q(10, 3) and A == Q(237977600, 467181) and B == A/s**3
    assert A < 510 and B < 700 and A*B < 600**2
    assert t*Q(10, 3)-t**3*600/6 == Q(37, 240) > Q(3, 20)
    # Independent position-space calculation, before smoothing.
    C = translated(f, g, t)
    mass, value = crossing(f, g, t)
    assert mass == Q(464668740282184989667, 1401346517819204756250)
    assert value == Q(552629466587165771480903, 3339875867469104669062500)
    assert value == C and crossing(g, f, t) == (mass, C)
    assert C == translated(g, f, t) == -translated(f, g, -t)
    assert (C-t*K)**2 <= t**6*A*B/36
    assert Q(16546, 100000) < C < Q(16547, 100000)
    assert translated(f, g, Q(0)) == 0
    # Without overlap the linear term vanishes. At small enough time
    # every constituent interval remains nested, giving exact zero.
    inner = weight(a/2, b/2)
    assert b/2+t < a and pairing(f, inner) == 0
    assert translated(f, inner, t) == 0 and crossing(f, inner, t) == (0, 0)
    # Also exercise a negative bracket, the sum-of-radii boundary and
    # complete separation, outside the nested example in the text.
    for shift in (Q(3, 10), Q(9, 10), Q(6, 5), Q(3, 2), Q(2)):
        _, value = crossing(f, g, shift)
        assert value == translated(f, g, shift)
    assert crossing(f, g, Q(3, 2))[1] < 0 and crossing(f, g, Q(2)) == (0, 0)
    print(f"Crossing average  mass {float(mass):.9f}, normalized bracket {float(C):.9f}.")
    print("Fixed nested pair  r=1, s=9/10, t=1/20. Commutator / (2i) exceeds pi*c/20.")


def cosine_check(profile):
    # Project the *original interval lapses* onto cos(n pi x). This
    # does not evaluate the piecewise expression for F''. The zero
    # mode vanishes because F' vanishes at both ends.
    a, b, j = profile
    nodes = 1024
    dx = (b-a)/nodes
    samples = []
    for i in range(nodes):
        v = a + (i + Q(1, 2))*dx
        samples.append((float(v), float(dx*evaluate(j, v))))
    def coefficient(p):
        return fsum(k*(v*cos(p*v)-sin(p*v)/p) for v, k in samples)
    norm = 2*fsum(coefficient(n*pi)**2 for n in range(1, 321))
    assert abs(norm/float(pairing(profile, profile))-1) < 1e-9


def verify():
    profiles = [weight(Q(1, 4), Q(3, 4)), weight(Q(1, 8), Q(1, 2), 4),
                weight(Q(1, 2), Q(7, 8)), weight(Q(5, 8), Q(15, 16), 5)]
    for f in profiles:
        variations(f)
        assert pairing(f, f) > 1/(f[1]-f[0])
        for g in profiles:
            assert (pairing(f, g) > 0) == (max(f[0], g[0]) < min(f[1], g[1]))
    nested_pair()
    cosine_check(profiles[0])
    print("Geodesic length  36 endpoint variations, 16 radial pairings and a cosine sum verified.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled")
    verify()
