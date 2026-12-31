"""Independent checks for packet range, synthesis, tower tests and scalar smearing.

Python 3.10+ and the standard library only. Exact rational arithmetic
checks the moment cancellations and interpolation. Floating-point tests
illustrate the integral and asymptotic scale, never a proof of a limit.
"""
from fractions import Fraction as Q
from math import (ceil, cos, erfc, exp, factorial, floor, fsum, lgamma,
                  log, pi, sin, sqrt)


def multiply(a, b):
    out = [Q(0)] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def inner(a, b):
    """Integral of a(x)b(x) on the frequency band [1,2]."""
    return sum(c * Q(2**(j+1)-1, j+1) for j, c in enumerate(multiply(a,b)))


def shifted_legendre(n):
    # P_m(2x-3), with squared norm 1/(2m+1).
    polys = [[Q(1)], [Q(-3),Q(2)]]
    for m in range(1,n):
        new = [Q(2*m+1,m+1)*v for v in multiply(polys[1],polys[-1])]
        for j, v in enumerate(polys[-2]):
            new[j] -= Q(m,m+1)*v
        polys.append(new)
    return polys[:n+1]


def moment_density(moments):
    """Minimum squared-norm real band density for these moments."""
    a = [Q(0)]*len(moments)
    energy = Q(0)
    for j, p in enumerate(shifted_legendre(len(moments)-1)):
        value = sum(u*v for u,v in zip(p,moments))
        for m, c in enumerate(p):
            a[m] += (2*j+1)*c*value
        energy += (2*j+1)*value**2
    assert inner(a,a) == energy
    for j, v in enumerate(moments):
        assert inner(a,[0]*j+[1]) == v
    return a,energy


def matching():
    # A polynomial sum c_j i^j u^j is reproduced through order 2n.
    # The extra zero moments control the remainder despite large weights.
    for n in (1,2,4,8,12,16,24):
        coeffs = [Q((-1)**(j//2)*(j+1),3**j) for j in range(n+1)]
        m = [factorial(j)*v for j,v in enumerate(coeffs)] + [Q(0)]*n
        a, E = moment_density(m)
        assert len(a) == 2*n+1 and E > 0
    # Distinct diagnostic. Unit band [1,2], match successive derivatives
    # of exp(3iu) at zero. These energies refer only to this 1D test.
    for n in (2,4,8):
        _, E = moment_density([3**j for j in range(n+1)])
        print(f"Band check, order {n:2d}     minimum squared norm {E}")


def annihilation():
    # After z=a cos(theta), the moment factor is z^j sin^14(theta).
    # Laurent coefficients in exp(i theta) vanish above degree j+14.
    base = [Q(1,2),Q(0),Q(1,2)]
    sine2 = [-Q(1,4),Q(0),Q(1,2),Q(0),-Q(1,4)]
    w = [Q(1)]
    for _ in range(7):
        w = multiply(w,sine2)
    for n in range(33):
        half = len(w)//2
        assert half == n+14 and w == w[::-1] and sum(w)==0
        # The last coefficient is nonzero, testing the boundary of the cutoff.
        assert w[-1] != 0
        # Pair against an off-band cosine in complex Laurent coordinates.
        for j in [n+15,n+20]:
            wave = [Q(1,2)]+[Q(0)]*(2*j-1)+[Q(1,2)]
            assert multiply(w,wave)[half+j]==0
        w = multiply(w,base)


def energy_rate():
    # Check the two unequal slopes separately in the factorial estimates.
    for a in (Q(1,3),Q(20),Q(101,5)):
        for k in (64,1024,10**5,10**8):
            for m in (floor(a*k)+1,ceil(a*k)):
                ratio=2*lgamma(m+1)/(k*log(k))
                assert 2*m*(log(m)-1)/(k*log(k)) <= ratio
                assert ratio <= 2*m*log(m)/(k*log(k))
    # Verify the range coefficient at the sample t=0, s=-1/4.
    s = Q(-1,4)
    assert (-s-s*s/2)/10 == Q(7,320)
    assert Q(7,320)*20*Q(1,40) == Q(7,640)
    assert 2.4142e6 < 2*(1+sqrt(2))/(20*1e-7) < 2.4143e6
    assert 3.4142e6 < 2*(2+sqrt(2))/(20*1e-7) < 3.4143e6


def angular_tests():
    """Direct angular integrals for the trace-free Hessian in Theorem 20."""
    def norm2(coeff):
        return sum(2*x/(i+1) for i,x in enumerate(multiply(coeff,coeff)) if i%2==0)

    # For P(cos θ) the two diagonal Hessian entries differ by (1-z²)P''(z).
    # Integrate the square on [-1,1], omitting the common azimuthal factor.
    prev, poly = [Q(0)], [Q(1)]
    for ell in range(25):
        second = [j*(j-1)*x for j,x in enumerate(poly) if j>=2]
        diff = multiply([1,0,-1],second) if second else [Q(0)]
        hessian = norm2(diff)/2
        L = ell*(ell+1)
        if ell<2:
            assert hessian == 0
        else:
            assert hessian/(4*L*(L-2)) == norm2(poly)/8
        nxt = [Q(0)]+[Q(2*ell+1,ell+1)*x for x in poly]
        for j,x in enumerate(prev):
            nxt[j] -= Q(ell,ell+1)*x
        prev, poly = poly, nxt

    # The two transverse electric polarizations contract with (a,b;b,c).
    # Rotate their first indices by a quarter turn for the magnetic field.
    pol = [((1,0),(0,-1)), ((0,1),(1,0))]
    rot = [[[-v for v in row[1]],row[0]] for row in pol]
    for a,b,c in [(4,-3,9),(1,0,1),(0,1,0)]:
        def response(t):
            return a*t[0][0]+b*(t[0][1]+t[1][0])+c*t[1][1]
        assert [response(t) for t in rot] == [response(pol[1]),-response(pol[0])]


def collar_tests():
    """Exact radial blocks in a monomial basis, retaining their Gram matrix."""
    def solve(A,B):
        # Positive pivots also certify positive definiteness for symmetric A.
        n = len(A)
        rows = [a+b for a,b in zip(A,B)]
        for i in range(n):
            pivot = rows[i][i]
            assert pivot>0
            rows[i] = [x/pivot for x in rows[i]]
            for j in range(n):
                if j!=i:
                    c = rows[j][i]
                    rows[j] = [x-c*y for x,y in zip(rows[j],rows[i])]
        return [row[n:] for row in rows]

    for n in (3,4,7,8,12):
        rho = Q(1,64*n*n)
        loss = correction = top = count = 0
        for ell in range(n+1):
            # The sharp inner ball loses at least as much mass as any smooth
            # cutoff in this collar. Each radial block occurs 2ℓ+1 times.
            m = (n-ell)//2+1
            def gram(radius,shift=0):
                def moment(i,j):
                    e = 2*(ell+i+j)+3+shift
                    return radius**e/e
                return [[moment(i,j) for j in range(m)] for i in range(m)]
            G, M, S = gram(Q(1)), gram(1-rho), gram(Q(1),2)
            solve([[2*x-y for x,y in zip(a,b)] for a,b in zip(M,G)],G)
            mass, inv, square = solve(G,M), solve(M,G), solve(G,S)
            # Multiplication by r² stays in the space except at the last
            # radial power. Thus N_1=(1-r²)/2 needs projection only there.
            for j in range(m-1):
                assert all(square[i][j]==(i==j+1) for i in range(m))
            mult = 2*ell+1
            top += mult
            count += mult*m
            loss += mult*sum(1-mass[j][j] for j in range(m))
            correction += mult*sum((inv[i][j]-(i==j))*(inv[j][i]-(i==j))
                                   for i in range(m) for j in range(m))
        assert top == (n+1)**2 and count == (n+1)*(n+2)*(n+3)//6
        assert 0<correction<=4*loss and loss<=8*rho*(n+1)**4


def trace_shell():
    """Integrate Taylor probes on the ball by exact Cartesian sections."""
    # The unweighted section at height u has area π(1-u²). Integrating
    # (1-|y|²)/2 over the same disk gives π(1-u²)²/4. Divide by the
    # ball volume so the two constant masses are 1 and 1/5.
    plain = [Q(3, 4), 0, Q(-3, 4)]
    lapse = [Q(3, 16), 0, Q(-3, 8), 0, Q(3, 16)]

    def integrate(poly, density):
        return sum(2*c/(j+1) for j, c in enumerate(multiply(poly, density)) if j%2 == 0)

    assert integrate([1], plain) == 1 and integrate([1], lapse) == Q(1, 5)
    for n in (3, 4, 8, 12, 16, 24, 32):
        a, b = Q(n, 16), Q(n, 8)
        for k in (a, (a+b)/2, b):
            terms = [(-1)**(j//2)*k**j/factorial(j) for j in range(n+1)]
            cosine = [v if j%2 == 0 else 0 for j, v in enumerate(terms)]
            sine = [v if j%2 == 1 else 0 for j, v in enumerate(terms)]
            squared = [x+y for x, y in zip(multiply(cosine, cosine), multiply(sine, sine))]
            err = k**(n+1)/factorial(n+1)
            for weight, mass in ((plain, 1), (lapse, Q(1, 5))):
                assert abs(integrate(squared, weight)-mass) <= err*(2+err)*mass
                # A reproducing adjoint of norm at most two incurs at
                # most 3*err in the normalized ball norm.
                assert (Q(1, 5)+3*err)**2 < mass
        # Radial integrals of the two multipliers on this shell, after
        # suppressing the common angular and Fourier constants.
        assert (b*b-a*a)/2 == Q(3, 512)*n**2
        assert (b**4-a**4)/4 == Q(15, 262144)*n**4


def spherical(q):
    """q times the spherical Bessel function j_2(q)."""
    if abs(q)<0.1:
        return (q**3/15)*(1-q*q/14+q**4/504-q**6/33264)
    return (3/q**2-1)*sin(q)-3*cos(q)/q


def scalar(w,steps):
    # In u=wq, integrate out omega above q exactly. The Gaussian tail
    # beyond u=6 is negligible at the quoted precision.
    h=6/steps
    return sqrt(pi)/(15*w*w)*h*fsum(
        spherical(u/w)**2*exp(-u*u)*erfc(u)
        for u in (h*(j+0.5) for j in range(steps)))


def verify():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled")
    matching()
    annihilation()
    energy_rate()
    angular_tests()
    collar_tests()
    trace_shell()
    for w, expected in [(0.1,2.079),(0.01,260.778),(0.001,26178.456)]:
        a,b = (scalar(w,round(c/w)) for c in (60,120))
        assert abs(a-b) < 5e-8 and round(b,3)==expected
        print(f"Scalar check, width {w:.3f}    variance {b:.6f}    w²V {w*w*b:.8f}")
    assert abs(b*w*w-pi/120) < 2e-6
    print("Band moments, range constants, tower projections, collar traces, Fourier shells and scalar quadrature passed.")


if __name__ == "__main__":
    verify()
