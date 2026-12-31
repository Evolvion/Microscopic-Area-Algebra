"""Numerical cross-checks of the spacelike window and spherical averages.

Run with Python 3.10+ and the standard library. Quadrature is a diagnostic.
The finite implication uses an exact rational lower bound on exp(64).
"""
from fractions import Fraction as Q
from math import ceil, cos, erf, exp, fsum, pi, sin, sqrt


def sinc(x):
    return sin(x) / x if x else 1.0


def spatial(z, scale):
    """Second derivative of exp(-z^2/L)*cos(2z)*sinc(z/2)^2."""
    if abs(z) < 0.02:
        # Even Taylor series from the three cosines, through z^8.
        coeffs = (1, -25 / 12, 301 / 360, -605 / 4032, 28501 / 1814400)
        b = fsum(c * z**(2*i) for i, c in enumerate(coeffs))
        d = fsum(2*i*c * z**(2*i-1) for i, c in enumerate(coeffs) if i)
        dd = fsum(2*i*(2*i-1)*c * z**(2*i-2) for i, c in enumerate(coeffs) if i)
    else:
        n = 2*cos(2*z)-cos(z)-cos(3*z)
        n1 = -4*sin(2*z)+sin(z)+3*sin(3*z)
        n2 = -8*cos(2*z)+cos(z)+9*cos(3*z)
        b = n/z**2
        d = n1/z**2 - 2*n/z**3
        dd = n2/z**2 - 4*n1/z**3 + 6*n/z**4
    return exp(-z*z/scale)*(dd - 4*z*d/scale + (4*(z/scale)**2-2/scale)*b)


def time_mean(s, scale):
    """Integrate the clipped parabola in time before the signed spatial test."""
    u = -2*s-s*s
    if u <= 0:
        return 0.0
    return ((u/2 - 1/(4*scale))*erf(sqrt(scale*u))
            + sqrt(u/(pi*scale))*exp(-scale*u)/2)


def direct(scale, step):
    # Dimensionless z = Ls. Even kernel, only the negative side has signal.
    # This never uses the two rim delta functions of the proof.
    values, masses = [], []
    for i in range(ceil(8*sqrt(scale)/step)):
        z = (i+0.5)*step
        g = spatial(z, scale)
        values.append(g*time_mean(-z/scale, scale))
        masses.append(abs(g))
    return scale*step*fsum(values), 2*step*fsum(masses)


def endpoint(scale):
    # Integrate the two rim terms and the interior curvature separately.
    # With u = sqrt(L)*t the time density is exp(-u^2)/sqrt(pi).
    dz = 0.0025
    def bump(z):
        return exp(-z*z/scale)*cos(2*z)*sinc(z/2)**2

    antiderivative = [0.0]
    for i in range(ceil(8*sqrt(scale)/dz)):
        antiderivative.append(antiderivative[-1] + dz*bump((i+0.5)*dz))

    def integral(z):
        i = int(z/dz)
        if i >= len(antiderivative)-1:
            return antiderivative[-1]
        return antiderivative[i]+(z-i*dz)*bump((i*dz+z)/2)

    du = 0.001
    terms = []
    for i in range(round(8/du)):
        u = (i+0.5)*du
        r = sqrt(1-u*u/scale)
        a, b = scale*(1-r), scale*(1+r)
        terms.append(exp(-u*u)*(r*(bump(a)+bump(b))-(integral(b)-integral(a))/scale))
    return 2*du*fsum(terms)/sqrt(pi)


def spherical():
    for m in range(4, 14):
        a = 2.0**(-m)
        r = [1-a, 1+a, 1+3*a]
        coeff = [1, -2, 1]
        signal = fsum(c*max(0, 1-s*s)/2 for c, s in zip(coeff, r))
        assert signal == a-a*a/2
        for j in range(-80, 321):
            q = 2**(j/16)
            w = fsum(c*sinc(q*s) for c, s in zip(coeff, r))
            assert abs(w) <= 64*min(a*a*q, 1/q)+2e-15
            assert abs(w)*min(1, sqrt(pi/q)) <= 64*a**1.5


def finite():
    # e > 2.715 by the first six terms of the exponential series.
    assert sum(Q(1,d) for d in (1, 1, 2, 6, 24, 120)) > Q(543,200)
    L, eta = 2048, Q(1,10**7)
    lower = (Q(1,3*L)-640*eta)*Q(543,200)**64/1610-1
    assert lower > Q(7,2)*10**20 and lower**2 > 10**41
    # Finite net, one pair of actual states. The three budgets are independent.
    envelope = (640*eta + 80*Q(10,27)**32 + 640*40*Q(1,10**8)
                + Q(640,3)*1600*Q(1,10**11))
    assert envelope < Q(1,3*1024)


def verify():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled")
    finite()
    spherical()
    print("Window    L      direct L*I     by parts L*I    total variation")
    for scale in (256, 1024, 2048):
        first, _ = direct(scale, 0.01)
        value, mass = direct(scale, 0.005)
        second = endpoint(scale)
        print(f"       {scale:5d}     {value:.8f}      {second:.8f}      {mass:.6f}")
        assert abs(first-value) < 5e-6 and abs(value-second) < 5e-6
        assert value > 1/3 and 0 < mass < 64
    print("Three-sphere response, Gaussian window and both rational cost bounds passed.")


if __name__ == "__main__":
    verify()
