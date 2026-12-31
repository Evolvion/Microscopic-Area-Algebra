"""Independent finite tests for the manuscript. Only the standard library is needed."""

from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import product
from math import cos, isclose, pi, sin

from checks.radial import rows, solve


def three_signs():
    """Compute each marginal score directly by summing the eight reference atoms."""
    for d, u in [(F(0), F(1)), (F(3, 5), F(4, 5)), (F(12, 13), F(5, 13))]:
        mu = {(x, y, z): (1+d*x*y)/8 for x, y, z in product((-1, 1), repeat=3)}
        assert sum(mu.values()) == 1 and min(mu.values()) > 0
        for a, b, c in product((-2, 0, 1, F(3, 4)), repeat=3):
            score = {(x, y, z): a*x+b*(y-d*x)/u+c*z for x, y, z in mu}

            def norm2(indices):
                mass, tangent = {}, {}
                for state, p in mu.items():
                    key = tuple(state[i] for i in indices)
                    mass[key] = mass.get(key, 0)+p
                    tangent[key] = tangent.get(key, 0)+p*score[state]
                return sum(tangent[key]**2 / p for key, p in mass.items())

            assert norm2(()) == 0
            sp, sc = norm2((0, 2)), norm2((2,))
            gp = norm2((0, 1, 2))-sp
            gc = norm2((1, 2))-sc
            assert (sp, sc, gp, gc) == (a*a+c*c, c*c, b*b, (d*a+u*b)**2)
            assert gc-gp <= d*(sp-sc+gp)


def sine_packets():
    """Evaluate the autocorrelation and odd-grid quadrature of the extremizer."""
    for m in range(1, 33):
        a = [sin((j+1)*pi/(m+1)) for j in range(m)]
        lag = [sum(x*y for x, y in zip(a, a[j:])) for j in range(m+1)]
        grid = [cos((2*j+1)*pi/(m+1)) for j in range(m+1)]
        values = [abs(sum(x*complex(cos(j*t), sin(j*t)) for j, x in enumerate(a)))**2
                  for t in ((2*k+1)*pi/(m+1) for k in range(m+1))]
        for k in (0, 1):
            avg = sum(p*c**k for p, c in zip(values, grid))/(m+1)
            assert isclose(avg, lag[k], abs_tol=1e-12)
        assert isclose(lag[1], lag[0]*max(grid), abs_tol=1e-12)


def cutoffs():
    """Enumerate the random cutoffs, including the zero and capped atoms."""
    beta = F(3, 4)
    for n in range(1, 32):
        frac = [F(1, i+2) for i in range(n)]
        z = [F(1, (i+1)**2) for i in range(n)]
        survival = [F(1), *(x/beta for x in frac), F(0)]
        p = [a-b for a, b in zip(survival, survival[1:])]
        assert sum(p) == 1 and min(p) > 0
        assert all(beta*sum(p[i+1:]) == frac[i] for i in range(n))
        assert beta*sum(v*sum(z[:k]) for k, v in enumerate(p)) == sum(
            f*t for f, t in zip(frac, z))


def paired_register():
    """Four actual outcomes, natural logarithms, and both branch inequalities."""
    with localcontext() as ctx:
        ctx.prec = 70
        g, p, k, w = D(2).ln(), D(1)/3, D(2), D(10)
        v = g*g*p*(1-p)
        outcomes = list(product((0, 1), repeat=2))

        def area(x, y):
            return w + g*(x+y-2*p) - k*(x-p)*(y-p)/(p*(1-p))

        def mean(q, power=1):
            return sum(q**(x+y)*(1-q)**(2-x-y)*area(x, y)**power for x, y in outcomes)

        def kl(q):
            return q*(q/p).ln() + (1-q)*((1-q)/(1-p)).ln()

        tiny = D('1e-63')
        assert min(area(*z) for z in outcomes) > 0
        assert abs(mean(p)-w) < tiny
        assert abs(mean(p, 2)-w*w-2*v-k*k) < tiny
        for j in range(1, 8):
            t = D(10)**(-2*j)  # squared amplitude, unit target
            q = p-t/(2*g)
            assert 0 < p-t/g < q < p
            assert w-(w+g*((p-t/g)-p))-t < kl(p-t/g)
            assert w-mean(q)-t >= 2*kl(q) > 0
            assert abs(w-mean(q)-t-k*t*t/(4*v)) < tiny
        assert abs(2*kl(q)/t**2-1/(4*v)) < D('1e-12')


def depth_bins():
    """Check Appendix E pairwise inequalities before taking mixtures."""
    grids = [list(range(n+1)) for n in (1, 2, 3, 7, 12, 19, 24)]
    grids += [[0, 1, 2, 5, 17, 100, 101], [0, 50, 75, 76, 80, 90, 99, 100]]
    grids += [[1-F(1, k)**i for i in range(12)]+[1] for k in (2, 3, 5)]
    for mesh in grids:
        a = rows(mesh)
        w, _ = solve(mesh)
        x = [F(b)/mesh[-1] for b in mesh[:-1]]
        depth = [1-b*b for b in x]
        bins = {}
        for i, t in enumerate(x):
            label = 0
            while 2**(label+1)*(1-t) <= 1:
                label += 1
            bins.setdefault(label, []).append(i)
        assert all(sum(w[i] for i in indices) <= F(7, 3) for indices in bins.values())
        mass = [{l: sum(row[i] for i in idx) for l, idx in bins.items()} for row in a]
        for j, row in enumerate(a):
            level = next(l for l, idx in bins.items() if j in idx)
            assert mass[j][level]+mass[j].get(level+1, 0) >= F(1, 2)
            for i in range(j+1):
                overlap = sum(s*t/r for s, t, r in zip(a[i], row, w))
                assert 0 <= overlap <= depth[j]/depth[i]
                assert overlap <= 16*sum(mass[i][l]*mass[j][l] for l in bins)


def verify():
    for check in (three_signs, sine_packets, cutoffs, paired_register, depth_bins):
        check()
        print(check.__name__, "passed")
