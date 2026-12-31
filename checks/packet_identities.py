"""Independent finite calculations for the surface and wave estimates.

Derive the scalar curvature coefficient from the Christoffel symbols.
After imposing the TT conditions this is a quadratic form in the first
derivatives plus a bilinear form in the value and second derivatives.
Test a complete basis by polarization. All arithmetic is rational.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import comb

AXES = range(3)
PAIRS = list(combinations_with_replacement(AXES, 2))
TRIPLES = list(product(AXES, repeat=3))


def indices(i, j, *d):
    return (*sorted((i, j)), *sorted(d))


def tt_basis(order):
    """Basis of symmetric tensor derivatives at a point in three dimensions."""
    columns = [(*ij, *d) for ij in PAIRS
               for d in combinations_with_replacement(AXES, order)]
    equations = [[indices(i, i, *d) for i in AXES]
                 for d in combinations_with_replacement(AXES, order)]
    if order:
        equations.extend([indices(i, j, i, *d) for i in AXES]
                         for j in AXES
                         for d in combinations_with_replacement(AXES, order-1))
    rows = [[Q(eq.count(c)) for c in columns] for eq in equations]
    pivots = []
    for i in range(len(rows)):
        row = rows[i]
        col = next(k for k, x in enumerate(row) if x)
        pivots.append(col)
        rows[i] = [x/row[col] for x in row]
        for j, other in enumerate(rows):
            if j != i:
                rows[j] = [x-other[col]*v for x, v in zip(other, rows[i])]
    basis = []
    for k in range(len(columns)):
        if k not in pivots:
            vals = {c: int(i == k) for i, c in enumerate(columns)}
            for i, p in enumerate(pivots):
                vals[columns[p]] = -rows[i][k]
            assert all(sum(vals[c] for c in eq) == 0 for eq in equations)
            basis.append(vals)
    return basis


def curvature(h, p, q):
    """R_2 of I + lambda h from the inverse metric and Ricci tensor."""
    def gamma(i, j, k, *d):
        # Gamma^i_jk at first order, with an optional extra derivative.
        t = q if d else p
        return (t[indices(i, k, j, *d)] + t[indices(i, j, k, *d)]
                - t[indices(j, k, i, *d)]) * Q(1, 2)

    def second(i, j, k, a):
        # d_a Gamma^i_jk at second order from the inverse metric.
        return -sum(p[indices(i, l, a)]*gamma(l, j, k)
                    + h[indices(i, l)]*gamma(l, j, k, a) for l in AXES)

    ricci = sum(second(k, i, i, k) - second(k, i, k, i)
                for k, i in product(AXES, repeat=2))
    connection = sum(gamma(k, k, l)*gamma(l, i, i)
                     - gamma(k, i, l)*gamma(l, i, k) for i, k, l in TRIPLES)
    inverse = -sum(h[indices(i, j)]*(gamma(k, i, j, k)-gamma(k, i, k, j))
                   for i, j, k in TRIPLES)
    norm = sum(p[indices(i, j, k)]**2 for i, j, k in TRIPLES)
    laplacian = 2*norm + 2*sum(h[indices(i, j)]*q[indices(i, j, k, k)]
                                for i, j, k in TRIPLES)
    # Divergence freedom removes the other terms in d_i d_j(h_ik h_jk).
    double_div = sum(p[indices(i, k, j)]*p[indices(j, k, i)]
                     for i, j, k in TRIPLES)
    assert ricci + connection + inverse == Q(1, 4)*(2*laplacian-norm-2*double_div)


def all_tensors():
    hs, ps, qs = map(tt_basis, range(3))
    assert tuple(map(len, (hs, ps, qs))) == (5, 12, 21)
    h0, p0, q0 = [dict.fromkeys(v[0], Q(0)) for v in (hs, ps, qs)]
    for p, r in combinations_with_replacement(ps, 2):
        curvature(h0, {k: p[k]+r[k] for k in p}, q0)
    for h, q in product(hs, qs):
        curvature(h, p0, q)


def radial_norms():
    """Direct differentiation of the polynomial in r, independent of beta integrals."""
    # Odd orders use one gradient after integer powers of the radial Laplacian.
    p = [Q((-1)**i * comb(6, i)) for i in range(7)]  # coefficient of r^(2i)
    norms = []
    for j in range(4):
        norms.append(sum(x*y/(2*i+2*l+3) for i,x in enumerate(p)
                         for l,y in enumerate(p)))
        if j < 3:
            norms.append(sum(4*i*l*x*y/(2*i+2*l+1) for i,x in enumerate(p)
                             for l,y in enumerate(p)))
            p = [2*i*(2*i+1)*x for i,x in enumerate(p) if i]
    return [v/norms[0] for v in norms]


def verify():
    all_tensors()
    print("Packet geometry  78 first-derivative and 105 mixed curvature coefficients verified.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled")
    verify()
