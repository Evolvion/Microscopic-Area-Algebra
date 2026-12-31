"""Exact primal and dual certificates for the concentric-diamond problem."""

from fractions import Fraction as F
from itertools import accumulate, combinations
from pathlib import Path

TABLE = Path(__file__).resolve().parents[1] / "paper" / "table.tex"


def rows(grid):
    """Build A directly from differences of the lapse, not the solver formula."""
    r = tuple(map(F, grid))
    if len(r) < 2 or r[0] != 0 or any(a >= b for a, b in zip(r, r[1:])):
        raise ValueError("need a strictly increasing grid beginning at zero")

    def lapse(b, t):
        return (b * b - t * t) / (2 * b) if b > t else F(0)

    result = []
    for t in r[:-1]:
        cum = [lapse(b, t) / lapse(r[-1], t) for b in r]
        result.append([b - a for a, b in zip(cum, cum[1:])])
    return result


def solve(grid):
    """Two triangular solves in O(n) field operations via three moments each."""
    x = [F(a) / grid[-1] for a in grid]
    n = len(x) - 1
    g, nu = [F(0)] * n, [F(0)] * n
    s0 = s1 = s2 = F(0)
    for i in reversed(range(n)):
        a, b = x[i:i + 2]
        residual = (1 - a*a)**2 - (s0 + 2*a*a*s1 + a**4*s2)
        g[i] = residual / ((b-a)*(1 + a/b)**2)
        if i:
            z = (b-a)*g[i]
            s0, s1, s2 = s0+z, s1+z/(a*b), s2+z/(a*b)**2
    w = [(b-a)/g[i] for i, (a, b) in enumerate(zip(x, x[1:]))]
    s0 = s1 = s2 = F(0)
    for i, (a, b) in enumerate(zip(x, x[1:])):
        a2 = a*a
        tail = s0 + 2*s1/(a*b) + s2/(a*b)**2 if i else F(0)
        z = (1/g[i]**2-tail)/(1+a/b)**2
        nu[i] = z*(1-a2)**2
        s0, s1, s2 = s0+z, s1+z*a2, s2+z*a2*a2
    return w, nu


def check(grid):
    A = rows(grid)
    w, nu = solve(grid)
    n = len(A)
    K = sum(w)
    assert min(w) > 0 and min(nu) > 0 and sum(nu) == K
    h = [F(b-a)/grid[-1] for a, b in zip(grid, grid[1:])]
    g = [d/t for d, t in zip(h, w)]
    assert all(a > b for a, b in zip(g, g[1:]))
    y = [F(1)-F(x)/grid[-1] for x in grid]
    z = [a+b for a, b in zip(y, y[1:])]
    Z = sum(d/r for d, r in zip(h, z))
    assert Z <= K <= Z+F(1, 3)
    for j, row in enumerate(A):
        assert sum(row) == 1 and min(row) >= 0 and row[j] > 0
        assert all(not a for a in row[:j])
        assert sum(a*a/t for a, t in zip(row, w)) == 1
        assert sum(a*r for a, r in zip(row, z)) >= y[j]
        assert sum(a*a/(d/r+d/3) for a, d, r in zip(row, h, z)) <= 1
        for i, c in enumerate(accumulate(row)):
            if i >= j:
                assert 1 - y[i+1]/y[j] <= c <= 1
    for i, col in enumerate(zip(*A)):
        assert sum(v*a*a for v, a in zip(nu, col)) == w[i]**2
    return Z, K, w[0]/K, w[-1]/K


def decimal(x, digits=6):
    """Nearest decimal, ties rounded up, computed with integers."""
    k = (2 * 10**digits * x.numerator + x.denominator) // (2*x.denominator)
    u, f = divmod(k, 10**digits)
    return f"{u}.{f:0{digits}d}"


def table():
    body = []
    for n in (2, 4, 8, 16, 32, 64):
        z, k, p, q = check(range(n+1))
        assert z == sum(F(1, 2*i+1) for i in range(n))
        body.append(" & ".join([str(n)] + list(map(decimal, (z, k, k-z, p, q)))) + r" \\")
    return r"""\begin{table}[htbp]
\centering
\small
\begin{tabular}{@{}rrrrrr@{}}
\toprule
$n$ & $Z$ & $K$ & $K-Z$ & $p_1$ & $p_n$ \\
\midrule
""" + "\n".join(body) + r"""
\bottomrule
\end{tabular}
\caption{Uniform radii. The first and last cells have equal width,
yet the optimum assigns much more vacuum variance to the last.
The entries are rounded from exact rational solutions of
\eqref{eq:solve}.}\label{tab:uniform}
\end{table}
"""


def verify():
    # Exhaust every subgrid of ten cells, including the one-cell grid.
    count = 0
    for k in range(10):
        for interior in combinations(range(1, 10), k):
            check([0, *interior, 10])
            count += 1
    for a in (F(1, 97), F(1, 2), F(98, 99)):
        _, k, p, _ = check([0, a, 1])
        assert k == 1/(1-a/2) and p == a/2
    for q in (F(1, 7), F(2, 3), F(99, 100)):
        n = 11
        z, _, _, _ = check([1-q**i for i in range(n)] + [1])
        assert z == 1+(n-1)*(1-q)/(1+q)
    assert TABLE.read_text(encoding="utf-8") == table()
    print(f"Radial certificates passed for {count + 12} grids, including the manuscript table.")


if __name__ == "__main__":
    verify()
