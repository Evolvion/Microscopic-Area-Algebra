"""Exact continuous-frequency certificates for the finite-error scan.

All integer weights are normalized by their total absolute mass. Nodes
x give radii x/400 around zero, with equal shares on the two signs.
The time measure is the positive continuous Chebyshev window in Appendix B
at scale beta on [-1/4,1/4]. No frequency grid is used for verification.
"""
import re
from pathlib import Path
from fractions import Fraction as Q
from math import comb, factorial

# beta, error in millionths, lower bound on VJ, nodes, signed weights
ROWS = (
    (6, 500, Q(17,10000), (0, 24, 69, 100),
     (-370196, 457971, -127325, 44508)),
    (7, 400, Q(55,10000), (0, 19, 55, 93),
     (-3846221, 4753272, -1144660, 255847)),
    (9, 300, Q(55,1000), (0, 14, 41, 69, 94),
     (-3732212, 4631458, -1188498, 369311,
      -78521)),
    (13, 200, 30, (0, 9, 27, 47, 66, 84, 96),
     (-361752769, 446561968, -113737738, 41247254,
      -17096841, 6491799, -1718192)),
    (17, 150, 20000, (0, 7, 20, 35, 51, 66, 79, 90, 97, 100),
     (-34545724150, 43708561344, -12294261307, 4441227558,
      -2036778639, 1197984792, -771038113, 516747903,
      -352201932, 135474263)),
    (25, 100, 20000000000, (0, 5, 13, 24, 34, 44, 55, 64, 65, 74, 82, 89, 95, 99, 100),
     (-31935914554406, 42333588047367, -13469444678794, 4772381380376,
      -2662232270791, 1479125002149, -920624069213, 482089342140,
      184335329694, -487024503794, 395850612933, -292923176811,
      219576737548, -231836744803, 133053549185)),
)


def polynomials(beta, nodes, weights, n):
    """Integer coefficients for C(1-u) P(u), where u=(k/(4 beta))².

    C(v) is cosh(beta sqrt(v)) and P(u) is the spatial transform,
    both cut after degree n. Each coefficient vector uses a common
    positive denominator. Return Bernstein numerators of degree 2n.
    """
    d = 2*n
    fact = factorial(d)
    f = [factorial(i) for i in range(d+1)]
    mass = sum(map(abs, weights))
    dc = fact
    dp = mass*fact*100**d
    c = [0]*(n+1)
    p = []
    tail = Q(2*beta**(d+2),factorial(d+2))
    assert 2*beta**2 <= (d+3)*(d+4)
    for j in range(n+1):
        a = beta**(2*j) * (fact//f[2*j])
        for i in range(j+1):
            c[i] += (-1)**i * comb(j,i)*a
        moment=sum(w*x**(2*j) for x,w in zip(nodes,weights))
        p.append((-1)**j * a * 100**(d-2*j)*moment)
    # |CP - C_n P_n| <= tail + C_n(1)*tail because |P| <= 1.
    assert (1+Q(c[0],dc))*tail < Q(1,1000)
    product = [0]*(d+1)
    for i,x in enumerate(c):
        for j,y in enumerate(p):
            product[i+j] += x*y
    # u^j has Bernstein coefficients binom(i,j)/binom(d,j).
    scaled=[v*f[j]*f[d-j] for j,v in enumerate(product)]
    b=[sum(comb(i,j)*scaled[j] for j in range(i+1)) for i in range(d+1)]
    return b,dc*dp*fact,Q(c[0],dc)


def certify(b,den,depth=0):
    """Convex hull property and exact subdivision at the midpoint."""
    if max(map(abs,b))*1000 <= 1049*den:
        return depth
    assert depth < 14, "Bernstein enclosure failed"
    d=len(b)-1
    left,right=[],[]
    for i in range(d+1):
        left.append(b[0] << (d-i))
        right.append(b[-1] << (d-i))
        b=[a+c for a,c in zip(b,b[1:])]
    return max(certify(left,den << d,depth+1),
               certify(right[::-1],den << d,depth+1))


def printed_rows():
    """Read the actual inputs, signal bounds and conclusions of Table I."""
    path = Path(__file__).resolve().parents[1] / "paper" / "conetable.tex"
    rows = path.read_text().split(r"\bottomrule")[0].split(r"\midrule")[1:]
    assert len(rows) == len(ROWS)
    for row in rows:
        head = [x.strip() for x in row.split("&",4)[:4]]
        beta, error, signal = int(head[0]), int(head[1]), Q(head[2])
        floor = Q(head[3].replace(r"$2\times10^{10}$", "20000000000"))
        pairs = re.findall(r"\$\((\d+),(-?\d+)\)\$",row)
        nodes, weights = zip(*[(int(x),int(y)) for x,y in pairs])
        yield (beta,error,floor,nodes,weights), signal/10**6


def verify():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled")
    for data,(printed,signal_floor) in zip(ROWS,printed_rows(),strict=True):
        assert data == printed
        beta,err,floor,nodes,weights = data
        assert len(nodes)==len(weights) and nodes[0]==0
        assert list(nodes)==sorted(set(nodes)) and nodes[-1]<=100
        assert sum(weights[1:])>=0
        for x,w in zip(nodes[1:],weights[1:]):
            # Only positive weights are allowed to see the clipping kink.
            assert w>0 or 2*Q(x,400)-Q(x,400)**2 >= Q(1,16)
        mass=sum(map(abs,weights))
        signal=sum(w*(Q(x,400)-Q(x,400)**2/2-Q(1,32*beta))
                   for x,w in zip(nodes[1:],weights[1:]))/(20*mass)
        b,den,cosh_lower=polynomials(beta,nodes,weights,60)
        depth=certify(b,den)
        assert depth<=6 and signal>signal_floor
        bound=(signal_floor-Q(err,10**6))*cosh_lower*Q(20,21)
        if beta==25:
            # At nested cuts remove the tiny Fourier mass at zero.
            # The resulting test has total variation at most 1+q.
            q=Q(3,10**11)
            assert Q(21,20)/cosh_lower < q
            gap=signal_floor-(1+q)*Q(err,10**6)
            assert gap>0 and gap**2 > floor*q**2
            print("Nested commutator slope times packet loss exceeds",floor)
        if beta==13:
            assert Q(21,20)/cosh_lower<Q(475,10**8)
            assert len(nodes)*2-1==13
            assert Q(200,10**6)+5*Q(5,10**6)+Q(25,3*10**7) < signal_floor
        assert bound>0 and bound**2 > floor
        print(f"Continuous scan   error {err/10**6:.6f}    "
              f"VJ > {floor}    b={beta}    depth {depth}")
    # Three positions at t = 0. No averaging or time mesh is needed.
    assert Q(1,1000)+Q(40,10000)+Q(1600,3*10**7) < Q(7,1280)
    print("The printed weights and all continuous-frequency certificates passed.")


if __name__=="__main__":
    verify()
