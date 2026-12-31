"""Independent finite tests for the length on a smooth Virasoro orbit.

The main calculation uses the full vacuum Gram matrix at each level.
The Ward vector and the global descendants are evaluated independently
of the anchored current construction. Only the standard library is used.
"""
import re
from fractions import Fraction as Q
from functools import lru_cache
from math import (acosh, asinh, comb, cos, exp, expm1, factorial, fsum, gcd,
                  isclose, log, pi, prod, sin, sinh, sqrt)
from pathlib import Path

if __package__:
    from .nonlinear import bump, nodes
    from .pulses import parameters
else:
    from nonlinear import bump, nodes
    from pulses import parameters


def words(n, ceiling):
    """Ordered negative-mode monomials with no final L_{-1}."""
    if not n:
        yield ()
    for i in range(min(n, ceiling), 1, -1):
        for rest in words(n-i, i):
            yield (i,)+rest


def ward(w):
    # Evaluate at the disk points (0,1). The rightmost S factor
    # supplies m-1. Each preceding derivative counts the remaining degree.
    value = w[-1]-1
    for i in range(1, len(w)):
        value *= sum(w[i:])
    return value


def solve(matrix, target):
    """Fraction-free elimination with primitive rows and an exact residual check."""
    a = [row+[v] for row, v in zip(matrix, target)]
    n = len(a)
    for k in range(n-1):
        assert a[k][k] > 0
        for i in range(k+1, n):
            if not a[i][k]:
                continue
            d = gcd(a[k][k], a[i][k])
            p, q = a[k][k]//d, a[i][k]//d
            tail = [p*x-q*y for x, y in zip(a[i][k+1:], a[k][k+1:])]
            common = gcd(*tail)
            assert common > 0
            a[i][k:] = [0]+[v//common for v in tail]
    assert a[-1][-2] > 0
    x = [Q(0)]*n
    for i in reversed(range(n)):
        x[i] = (a[i][-1]-sum(a[i][j]*x[j] for j in range(i+1, n)))/Q(a[i][i])
    for row, v in zip(matrix, target):
        assert sum(z*t for z, t in zip(row, x)) == v
    return x


def virasoro(c, limit, *, project=False):
    """Vacuum-block derivative terms, followed by removal of all descendants."""
    c = Q(c)
    # (m^3-m)/6 is integral. Clear only the denominator of c/2.
    scale, central = (c/2).denominator, (c/2).numerator

    @lru_cache(None)
    def lower(m, w):
        # Apply scale L_m, keeping any nonordered intermediate words.
        if not w:
            return {}
        a, t = w[0], w[1:]
        result = {(a,)+y: k for y, k in lower(m, t).items()}
        if m < a:
            more = {(a-m,)+t: (m+a)*scale}
        elif m == a:
            more = {t: 2*m*sum(t)*scale+central*((m**3-m)//6)}
        else:
            more = {y: (m+a)*k for y, k in lower(m-a, t).items()}
        for y, k in more.items():
            result[y] = result.get(y, 0)+k
        return result

    @lru_cache(None)
    def entry(row, col):
        if not row:
            return int(not col)
        return sum(k*entry(row[1:], y) for y, k in lower(row[0], col).items())

    def highest(n, basis, x):
        # The projector onto ker L_1 at weight n is a sum of
        # a_r L_{-1}^r L_1^r. Commuting L_1 through gives
        # a_0 = 1 and a_r = -a_{r-1}/(r (2n-r-1)).
        # lower returns scale L_1. A terminal L_{-1} kills the vacuum.
        y = dict(zip(basis, x))
        answer, a = Q(0), Q(1)
        for r in range(n-1):
            answer += a * sum(v*ward((1,)*r+w) for w, v in y.items())
            if r == n-2:
                break
            a /= -(r+1)*(2*n-r-2)*scale
            image = {}
            for w, v in y.items():
                for t, k in lower(1, w).items():
                    if t and t[-1] > 1 and k:
                        image[t] = image.get(t, 0) + v*k
            y = image
        return answer

    def descendant(h, j):
        return Q(comb(h+j-1, j)**2, comb(2*h+j-1, j))

    global_blocks, raw, price = {}, {}, {}
    for n in range(2, limit+1):
        basis = list(words(n, n))
        target = list(map(ward, basis))
        gram = [[entry(w, t) for t in basis] for w in basis]
        scales = [scale**len(w) for w in basis]
        assert all(gram[i][j]*scales[j] == gram[j][i]*scales[i]
                   for i in range(len(basis)) for j in range(i))
        rhs = [z*v for z, v in zip(scales, target)]
        x = solve(gram, rhs)
        raw[n] = sum(v*q for v, q in zip(target, x))
        g = raw[n]-sum(y*descendant(h, n-h) for h, y in global_blocks.items())
        if project:
            assert highest(n, basis, x) == g
        if n % 2:
            assert g == 0
            continue
        global_blocks[n] = g
        price[n] = c**2*g*n*comb(2*n-1, n)/12
        if n == 2:
            assert price[n] == c
        else:
            mass, ratio = parameters(n)
            pair = mass*c/(c+ratio)
            assert price[n] == pair if n == 4 else price[n] > pair
    # Reconstruct the raw level coefficients from the product formula.
    # This checks the normalization separately from descendant subtraction.
    previous = Q(0)
    for n, value in raw.items():
        total = sum(12*part/c**2 * prod(Q(n-j, n+j) for j in range(1, h))
                    for h, part in price.items() if h <= n)
        assert previous < n*value == total
        if c > 1:
            assert total < 12/(c-1)
        previous = total
    entry.cache_clear()
    lower.cache_clear()
    return raw, price


def singlet(n):
    """Coefficient from a separate level-one SU(2) calculation."""
    diagonal = sum(Q(2, k*(n-k)) for k in range(1, n))
    mixed = Q(0)
    for k in range(1, n):
        for m in range(1, n):
            value = 2*(min(n-k, n-m)-max(n-m-k, 0))
            assert value == 2*min(k, n-k, m, n-m)
            mixed += Q(value, k*(n-k)*m*(n-m))
    assert 0 < mixed <= Q(32, n)
    return (diagonal + 2*mixed)/3


def projection_check():
    """Compare two exact extractions of the single-current shares at c = 13."""
    c = Q(13)
    _, price = virasoro(c, 22, project=True)
    shares = {n: (c-1)*v/c**2 for n, v in price.items()}
    assert shares[2] == (c-1)/c
    assert shares[4] == 14*(c-1)/(3*c*(5*c+22))
    kept = Q(0)
    for n in range(2, 23, 2):
        assert shares[n] > 0
        kept += shares[n]
        assert kept < 1
    assert round(kept*10**8) == 99788249
    print(f"c = 13   exact projection and descendant subtraction agree through "
          f"weight 22. Finite share {float(kept):.10f}.")


def coefficient_check():
    raw, _ = virasoro(1, 20)
    for n, value in raw.items():
        assert value == singlet(n)
    # Read the printed rows. Both finite prices must be recovered independently
    # of the total predicted by the current argument. No estimate of the tail.
    src = (Path(__file__).resolve().parents[1]/"paper/orbit-proof.tex").read_text()
    table = src.split(r"\label{orb:share}", 1)[1].split(r"\hline", 1)[1].split(r"\end{array}", 1)[0]
    rows = [[Q(x.strip()) for x in line.split("&")]
            for line in table.split(r"\\") if line.strip()]
    assert [row[0] for row in rows] == [Q("1.01"), Q("1.1"), Q("1.5"), 2, 10, 25, 100, 1000]
    guide = (Path(__file__).resolve().parents[1]/"index.html").read_text()
    bars = re.findall(r'<tr data-shares="([0-9 ]+)"><th scope="row">([0-9.]+)</th>'
                      r'.*?width:([0-9.]+)%.*?<output for="current-h">([0-9.]+)%', guide)
    assert [Q(c) for _, c, _, _ in bars] == [row[0] for row in rows]
    plotted = {Q(c): (list(map(int, data.split())), Q(width), Q(label))
               for data, c, width, label in bars}
    for c, p18, p20, pfull, percent in rows:
        _, w = virasoro(c, 20)
        a = sum(v for h, v in w.items() if h <= 18)
        b = a+w[20]
        full = c**2/(c-1)
        assert c < a < b < full
        assert all(round(x*10**6) == y*10**6 for x, y in ((a,p18), (b,p20), (full,pfull)))
        # Floor the exact ratio. Dividing the two rounded columns can overshoot.
        share = 100*(c-1)*b/c**2
        assert percent <= share < percent + Q(1, 10000)
        assert percent*10000 == (share*10000)//1
        series, width, label = plotted[c]
        assert percent == width == label
        assert series == [(10**6*sum(x for k, x in w.items() if k <= h))//full
                          for h in range(2, 21, 2)]
        if c == 2:
            assert (10000*a)//full == 6765 and (10000*b)//full == 6821
        print(f"c = {float(c):7g}   S18 = {float(a):11.6f}   S20 = {float(b):11.6f}   "
              f"certified share at least {float(percent):7.4f}%")
    print("Vacuum Gram systems and the SU(2) singlet agree through weight 20.")
    print("All printed prices, downward-rounded shares and 80 guide values passed.")


def endpoints():
    """Recover a finite change both from an anchored mean and a current square."""
    for b, x, a in [(-.93, .93, .3), (-.8, .7, -.21), (-1.25, .6, .76)]:
        def line(s, t):
            return 1+a*(s*s+s*t+t*t)

        def speed(t):
            return 1+3*a*t*t

        target = log(speed(b)*speed(x)/line(b, x)**2)
        # U(z) = z+a z^3 on the test interval. The integrands below are
        # regular at coincidence, including the end of the anchored path.
        def anchored(t):
            return 6*a*t/speed(t)-2*a*(2*t+b)/line(b, t)

        def mixed(s, t):
            return a/line(s, t)-a*a*(2*t+s)*(2*s+t)/line(s, t)**2

        q = list(nodes(b, x, 64))
        first = fsum(w*anchored(t) for t, w in q)
        second = fsum(v*w*mixed(s, t) for s, v in q for t, w in q)
        assert abs(first-target) < 2e-13 and abs(second-target) < 2e-13
    # In a chart where the generating vector field is x^3, the inverse
    # flow is U_t=x/sqrt(1+2*t*x*x). Transport the infinitesimal Weyl
    # shift and compare it with the logarithmic derivative of U_t'.
    for x in (-.73, -.2, .14, .85):
        for t in (-.19, .47):
            transported = -fsum(w*6*x/(1+2*s*x*x)**2 for s, w in nodes(0, t, 32))
            shift = -6*t*x/(1+2*t*x*x)
            assert abs(transported-shift) < 3.e-14
    print("Current shifts, anchored means and subtracted current squares passed.")


def thermal_check():
    """Compare the orbit mean to BTZ geodesics before removing the cutoff."""
    data = [(v, w*bump((v-.78)/.12)) for v, w in nodes(.66, .90, 72)]
    norm = fsum(w for _, w in data)

    def average(f):
        return fsum(w*f(v) for v, w in data)/norm

    def mean(c, rates):
        return c/6*average(lambda v: fsum(log(sinh(k*v)/(k*v)) for k in rates))

    for c, left, right in [(1., 12., 12.), (2.5, 1.3, 3.), (19., .9, 6.1)]:
        rates = 2*pi/left, 2*pi/right
        outer, inner = sum(rates)/2, (rates[0]-rates[1])/2
        gravity = 3/(2*c)
        expected = mean(c, rates)

        def endpoint(v, k):
            u, b = exp(k*v), exp(-k*v)
            return log((2*v)**2 * (k*u)*(k*b)/(u-b)**2)

        orbit = -c/12*average(lambda v: fsum(endpoint(v, k) for k in rates))
        assert isclose(orbit, expected, rel_tol=2e-13)

        def bulk(radius):
            # Hubeny, Rangamani and Takayanagi (5.44), t=0. Compute the
            # distance between the two finite-radius Poincare points.
            scale = sqrt((radius**2-outer**2)/(radius**2-inner**2))
            depth = sqrt((outer**2-inner**2)/(radius**2-inner**2))

            def point(x):
                return (scale*exp((outer+inner)*x), scale*exp((outer-inner)*x),
                        depth*exp(outer*x))

            def difference(v):
                a, b, z = point(-v)
                u, t, y = point(v)
                length = acosh(1+((u-a)*(t-b)+(y-z)**2)/(2*y*z))
                return (length-2*asinh(radius*v))/(4*gravity)

            return average(difference)

        coarse, fine = bulk(1024), bulk(4096)
        assert abs(fine-expected) < abs(coarse-expected)/15
        assert isclose((16*fine-coarse)/15, expected, rel_tol=2e-10, abs_tol=1e-12)

    # Heat the two chiralities at a fixed, unequal temperature ratio.
    c = 7.
    length = average(lambda v: 2*v)
    errors = []
    for k in (4., 16., 64., 256.):
        rates = k, k/2
        horizon = sum(rates)/2
        extensive = length*horizon/(4*(3/(2*c)))
        errors.append(1-mean(c, rates)/extensive)
    assert 0 < errors[-1] < .05
    assert all(b < a for a, b in zip(errors, errors[1:]))
    print("Geometric thermal means, BTZ cutoff extrapolation and horizon scaling passed.")


def scaled_bessel(h, x):
    """sqrt(x) J_{h-1/2}(x), using the small-argument series or recurrence."""
    if x < h/2:
        t = sqrt(2/pi)*x**h*2**h*factorial(h)/factorial(2*h)
        terms = [t]
        for j in range(1, 25):
            t *= -x*x/(2*j*(2*h-1+2*j))
            terms.append(t)
        return fsum(terms)
    u, v = sin(x), sin(x)/x-cos(x)
    for j in range(1, h-1):
        u, v = v, (2*j+1)*v/x-u
    return sqrt(2/pi)*v


def graph_check():
    """Quadrature diagnostics for a bent graph and a shrinking reference interval.

    Use a beta(5,5) weight. Its squared L2 norm and second moment are
    elementary. Tilt the graph by the chart U(x) = x + a*x^2 on the band.
    The main term has r = v, center a*v^2. The reference term is tested
    in the identity chart before multiplying by the module coefficient.
    """
    width = .625
    norm = 630**2/(17*comb(16, 8)*width)
    def beta(n, start, span):
        return [(start+span*t, w*630*(t*(1-t))**4) for t, w in nodes(0, 1, n)]

    radial, offsets = beta(96, .25, width), beta(20, 1, 1)
    moment = 1+1+3/11
    assert isclose(fsum(w*z*z for z, w in offsets), moment, rel_tol=1.e-13)
    frequencies = [pw for k in range(32) for pw in nodes(5*k, 5*k+5, 16)]
    def phase(t):
        return complex(cos(t), sin(t))

    # Check the horizontal isometry and the tilted bound separately.
    for h in (2, 4, 8):
        flat, bent = [], []
        a = .28
        for p, wp in frequencies:
            terms = [(r, w*scaled_bessel(h, p*r)) for r, w in radial]
            flat.append(wp*fsum(v for _, v in terms)**2)
            bent.append(wp*abs(sum(v*phase(p*a*r*r) for r, v in terms))**2)
        assert isclose(fsum(flat), norm, rel_tol=3.e-8)
        k = 2*a*(.25+width)
        assert 0 < fsum(bent) <= 2*norm/(1-k)

    # At h=2, K_2(z) = sqrt(2/π) (sin(z)/z - cos(z)). Check the
    # limiting coefficient of the weighted error divided by e^4
    # over the same finite momentum window by expanding K_2 at zero.
    weights = [(p, wp*(1+p)*abs(sum(w*phase(-p*r) for r,w in radial))**2)
               for p, wp in frequencies]
    predicted = moment**2/(72*pi)*fsum(w*p**3 for p,w in weights)
    relative = []
    for e in (.04, .02, .01, .005):
        def ref(p):
            return sum(w*phase(p*e*z/2)*scaled_bessel(2, p*e*z/2)
                       for z, w in offsets) / sqrt(p)
        actual = fsum(w*abs(ref(p))**2 for p,w in weights)
        relative.append(abs(actual/(predicted*e**4)-1))
    assert all(r < q/3 for q, r in zip(relative, relative[1:]))
    assert relative[-1] < .002
    print("Graph energies and the fourth-power reference error passed on 0 < p < 160.")


def spectral_check():
    """Integrate the Bessel product and the Laplace pairing independently."""
    for h in (2, 4, 6, 8, 10):
        for u, v, a in [(.94, .81, .21), (.71, .72, .12)]:
            x = (u*u+v*v+a*a)/(2*u*v)
            q0 = .5*log((x+1)/(x-1))
            old, q = q0, x*q0-1
            for m in range(1, h-1):
                old, q = q, ((2*m+1)*x*q-m*old)/(m+1)
            assert 0 <= q0-q <= sum(1/j for j in range(1, h))
            approx = fsum(w*exp(-a*p)*scaled_bessel(h, p*v)*scaled_bessel(h, p*u)/p
                          for k in range(int(10/a)+1)
                          for p, w in nodes(4*k, 4*k+4, 24))
            assert isclose(pi*approx, q, rel_tol=3e-10, abs_tol=2e-12)
        # Lowest-weight matrix element at time 0 and half-length v.
        v = .85
        test = fsum(w*p**(h-1)*exp(-p)*scaled_bessel(h, p*v)
                    for k in range(20) for p, w in nodes(4*k, 4*k+4, 24))
        lhs = 2**h*sqrt(2*pi)*test/factorial(h-1)
        assert isclose(lhs, (4*v/(1+v*v))**h, rel_tol=2e-11)
    print("Laplace amplitudes and the regulated vacuum variance kernels passed.")


def mixed_kernel(q, quadrature):
    """Mixed sum in the singlet, integrated without its asymptotic constants.

    Differentiating the level series in u = -log(1-z) gives
    8 [Li₂(1-exp(-u)) - u²/(2 expm1(u))]. Substitute the integral of
    t/expm1(t) for the dilogarithm, then integrate in u and swap order.
    """
    u = 2*q
    return 8*u*u*fsum(w*t*(u-1.5*u*t)/expm1(u*t) for t, w in quadrature)


def mixed_levels():
    """Compare the original double sum, harmonic formula and integral."""
    h, h2 = Q(0), Q(0)
    values = []
    for n in range(1, 49):
        mixed = 8*(n*h2-h)/n**2
        if n > 1:
            raw = fsum(2*min(k, n-k, m, n-m)/(k*(n-k)*m*(n-m))
                       for k in range(1, n) for m in range(1, n))
            assert abs(float(mixed)-raw) < 1e-14
            if n <= 18:
                assert singlet(n) == (4*h/n+2*mixed)/3
        values.append(float(mixed))
        h += Q(1, n)
        h2 += Q(1, n*n)
    quadrature = list(nodes(0, 1, 80))
    for z in (.1, .2, .4, .5):
        direct = fsum(b*z**j for j, b in enumerate(values, 1))
        assert abs(mixed_kernel(-.5*log(1-z), quadrature)-direct) < 2e-13
    print("Mixed singlet terms through level 48 and their integrated series passed.")


def profile_samples(arcsine):
    """Integrate on s<t, clustering nodes close to the singular boundaries."""
    grid = []
    for x, w in nodes(0, 1, 88):
        y = 1-x
        den = x**6+y**6
        grid.append((x**6/den, y**6/den, w*6*(x*y)**5/den**2))
    for a, b, wa in grid:
        for f, g, wf in grid:
            if arcsine:
                t, s = sin(pi*a/2)**2, sin(pi*a*f/2)**2
                half_gap = a*g/2
                # Both sine factors are evaluated away from the zero at π.
                diff = sin(pi*half_gap)*sin(pi*min(a-half_gap, b+half_gap))
            else:
                t, s, diff = a, a*f, a*g
            yield t+s, -log(4*diff), 2*a*wa*wf


def profile_check():
    """Evaluate the two limiting shapes and the unit-charge kernel directly."""
    quadrature = list(nodes(0, 1, 80))
    zeta3 = 1.2020569031595942854
    for arc in (False, True):
        data = list(profile_samples(arc))
        mean = 0 if arc else 1.5-log(4)
        second = pi*pi/6 if arc else 1.25+mean*mean
        assert abs(fsum(w for _, _, w in data)-1) < 2e-13
        assert abs(fsum(w*r for _, r, w in data)-mean) < 2e-12
        assert abs(fsum(w*r*r for _, r, w in data)-second) < 3e-11
        d = 1.e-8
        scale = log(8/d)
        pairs = [(scale+r+log(1-d*s/2), w) for s, r, w in data]
        # Q_1(coth q) = q coth q - 1.
        first = fsum(w*(q*(1+2/expm1(2*q))-1) for q, w in pairs)
        assert abs(first-(scale-1+mean)) < 1.1*d
        # The integrand below contains neither ζ(3) nor the cosine variance.
        full = fsum(w*(q*q/27+mixed_kernel(q, quadrature)/108) for q, w in pairs)
        leading = scale**2/27 + 2*pi*pi*scale/81
        expected = (second/27 - 2*zeta3/9) + (2*scale/27+2*pi*pi/81)*mean
        assert abs(full-leading-expected) < 2.2*d
        name = "arcsine" if arc else "flat"
        print(f"Radial law {name:7s}   E[R]={mean:.9f}   E[R²]={second:.9f}   "
              f"unit-charge noise at d=1e-8: {full:.9f}")
    print("Flat and arcsine profile integrals, including the constant at unit charge, passed.")


def verify():
    endpoints()
    thermal_check()
    graph_check()
    spectral_check()
    coefficient_check()
    projection_check()
    mixed_levels()
    profile_check()


if __name__ == "__main__":
    verify()
