"""Exact finite checks for the two-mode projections and joint readouts."""
from fractions import Fraction as Q
import json
from math import comb, factorial, isqrt
from pathlib import Path
import re


def rotation(a):
    """a is the squared mode overlap. Expand the rotated number vector."""
    j = 1
    while a**j > 1/(1+a):
        j += 1
    weights = [comb(j, k)*(1-a)**k*a**(j-k) for k in range(j+1)]
    assert sum(weights) == 1
    # Squared norm of the off-diagonal part acting on |0,j>.
    d2 = weights[0]*sum(weights[1:])
    assert a/(1+a)**2 <= d2 <= Q(1, 4)
    for n in range(2*j+2):
        w = a**n
        assert w*(1-w) <= d2
        assert w*(1-w) - a*w*(1-a*w) == (1-a)*w*(1-(1+a)*w)
    return j, d2


def symmetric_error(x, y):
    """Test the attainable effect errors in the two Pauli directions."""
    assert x*x+y*y == 1
    p = (1+x-y)/2
    assert 0 <= p <= 1
    for sign in (-1, 1):
        effect_error2 = ((x-p)**2+(sign*y-sign*(1-p))**2)/4
        assert effect_error2 == (x+y-1)**2/8
    assert (x+y)**2 == 1+2*x*y


def displaced_moments(j, row, q):
    """Compare Poisson differences with the Weyl formula at z² = 1/q."""
    x = Q(1, q)
    # After removing exp(x(y-1)), the generating function is a polynomial.
    values = [v*v for v in row[:2*j+1]]
    polynomial = []
    for k in range(2*j+1):
        polynomial.append(Q(values[0], factorial(j)*factorial(k))*x**(j+k))
        values = [b-a for a, b in zip(values, values[1:])]
    # Independently expand y^j L_j(x(2-y-1/y)).
    laguerre = [Q(0)]*(2*j+1)
    for a in range(j+1):
        coefficient = Q(comb(j, a), factorial(a))*x**a
        for r in range(2*a+1):
            laguerre[j-a+r] += coefficient*(-1)**r*comb(2*a, r)
    assert polynomial == laguerre and sum(polynomial) == 1
    first = sum(k*p for k, p in enumerate(polynomial))
    second = sum(k*(k-1)*p for k, p in enumerate(polynomial))
    mean = x+first
    variance = x*x+2*x*first+second+mean-mean**2
    assert mean == j+x and variance == x*(2*j+1)


def laguerre_entry(k, j, q):
    """Squared amplitude without exp(-1/q), from an associated Laguerre sum."""
    n, m = sorted((k, j))
    value = sum(Q(comb(m, n-i)*(-1)**i, q**i*factorial(i)) for i in range(n+1))
    return Q(factorial(n), factorial(m)*q**(m-n))*value**2


def witness(size, q, c):
    """Outward enclosures for the intercept, truncated slope and direct test."""
    lower = sum(Q(1, q**k*factorial(k)) for k in range(17))
    upper = lower+Q(2, q**17*factorial(17))
    factors = [q**k*factorial(k) for k in range(size)]
    scale = factors[-1]
    weights = [scale//f for f in factors]
    # Put all powers c^k over one denominator before summing the row.
    power = c.denominator**(size-1)
    powers = [c.numerator**k*c.denominator**(size-1-k) for k in range(size)]
    previous, row = [0]*size, [1]*size
    score, direct, total, slope, divisor = -size, -size, 0, 0, 0
    for j in range(size):
        if j <= 16 and 2*j < size:
            displaced_moments(j, row, q)
        denominator = scale*factors[j]
        numbers = [w*v*v for w, v in zip(weights, row)]
        # Recompute every entry in the small examples, and selected
        # edge and diagonal entries of the larger examples, independently.
        if size <= 25 or j in {0, 1, size//2, size-1}:
            for k in (range(size) if size <= 25 else {0, j, size-1}):
                assert Q(numbers[k], denominator) == laguerre_entry(k, j, q)
        peak = Q(max(numbers), denominator)/lower
        t = Q(sum(numbers), denominator)
        lo, hi = t/upper, t/lower
        d = Q(sum(k*v for k, v in enumerate(numbers)), denominator)/lower
        h = Q(sum(p*v for p, v in zip(powers, numbers)), power*denominator)/upper
        assert 0 < h <= lo and lo-h <= d*(1-c)
        units = isqrt((10**8*peak.numerator)//peak.denominator)+1
        r = Q(units, 10000)
        assert peak < r*r and (r-Q(1, 10000))**2 <= peak
        weight = 1/(1+r)
        score += weight*(1+lo**2)
        direct += weight*(1+h**2)
        slope += 2*weight*hi*d
        divisor += weight*(1+lo)
        total += weight*(1+hi)
        previous, row = row, [((j-k)*q+1)*v-j*q*u
                              for k, (u, v) in enumerate(zip(previous, row))]
    assert score > 0 and direct > 0
    return score/total, slope/divisor, direct/total


# R, q, floor(10^7 a_R), ceil(10^3 b_R), all rounded outwards.
CERTIFICATES = (
    (11, 3, 1476409, 3802),
    (12, 3, 1561141, 4231),
    (13, 3, 1634799, 4662),
    (25, 2, 2154154, 9636),
    (100, 1, 3036503, 42459),
    (343, 1, 3542236, 158299),
)


def published_rows():
    """Check the typeset rows and the guide's scaled integers against each other."""
    root = Path(__file__).resolve().parents[1]
    paper = (root/"paper"/"multisector.tex").read_text(encoding="utf-8")
    rows = re.findall(r"^\s*(\d+)\s*&\s*(\d+)\s*&\s*(\d+\.\d+)\s*&\s*(\d+\.\d+)", paper, re.M)
    printed = tuple((int(r), int(q), Q(a)*10**7, Q(b)*1000) for r, q, a, b in rows)
    assert printed == CERTIFICATES
    guide = (root/"guide"/"main.js").read_text(encoding="utf-8")
    block = re.search(r"const\s+certificates\s*=\s*(\[.*?\]);", guide, re.S)
    assert block and tuple(map(tuple, json.loads(block[1]))) == CERTIFICATES


def many_sectors():
    """Check all six rows and the printed bounds with rational arithmetic."""
    published_rows()
    targets = {11: 14726, 12: 15569, 13: 16301, 343: 35264}
    for size, q, intercept, slope in CERTIFICATES:
        c = 1-Q(1, 100000 if size == 343 else 10000)
        a, b, direct = witness(size, q, c)
        lo, hi = Q(intercept, 10**7), Q(slope, 1000)
        assert lo < a < lo+Q(1, 10**7) and hi-Q(1, 1000) < b < hi
        estimate = lo-hi*(1-c)
        assert estimate < a-b*(1-c) <= direct < Q(size, 2*(size+1))
        if size in targets:
            assert estimate > Q(targets[size], 100000)
        print(f"{size+1:3} labels, q={q}, c={float(c):.5f}   "
              f"table > {float(estimate):.8f}   direct > {int(direct*10**8)/10**8:.8f}")
    # The binary maximum (2-sqrt(2))/4 is strictly below the first bound.
    assert 0 < 2-4*Q(targets[11], 100000) and (2-4*Q(targets[11], 100000))**2 < 2


def verify():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled")
    assert rotation(Q(1, 2)) == (1, Q(1, 4))
    for pair in [(1, 4), (3, 4), (16, 25), (81, 100), (99, 100), (998001, 10**6)]:
        rotation(Q(*pair))
    for n in range(1, 31):
        for m in range(n+1):
            symmetric_error(Q(n*n-m*m, n*n+m*m), Q(2*n*m, n*n+m*m))
    assert (2-4*Q("0.14645"))**2 < 2 < (2-4*Q("0.14644"))**2
    print("Two-mode rotation and joint readout checks passed. Limiting error in (0.14644, 0.14645).")
    many_sectors()
    print("All six bounds passed. Twelve labels exceed the binary maximum.")


if __name__ == "__main__":
    verify()
