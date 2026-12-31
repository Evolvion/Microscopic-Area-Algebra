"""Verify the finite carrier estimates in the appendix with rational arithmetic.

The wave identities and the projection and trace estimates are analytic.
Here we check the numerical inequalities following from them. Every input
bound after rescaling is worst at the smallest allowed carrier.
"""
from fractions import Fraction as Q
from math import factorial

if __package__:
    from .packet_identities import radial_norms
else:
    from packet_identities import radial_norms


def beta(a, n):
    """Euler B(a,n) for a positive half-integer and n a positive integer."""
    result = 1 / a
    for j in range(1, n):
        result *= j / (a + j)
    return result


def envelope():
    """Squared norms relative to the unmollified bump's squared norm."""
    mass = beta(Q(3, 2), 13)
    moments = [beta(Q(3, 2) + j, 13 - 2*j) * 4**j
               * (factorial(6) // factorial(6-j))**2 / mass for j in range(7)]
    assert moments == radial_norms()
    radius = Q(1, 1000)
    dilation = 1 + radius
    retained = Q("0.995")
    assert radius**2 * moments[1] < (1-retained)**2
    for j in range(1, 7):
        assert moments[j] * dilation**(2*j) < 8**(2*j) * retained**2
    assert moments[1] * dilation**2 < 3 * Q("2.75")**2 * retained**2
    radial = beta(Q(5, 2), 13) / mass
    assert radial == Q(3, 29)
    for multiplicity, limit in [(1, Q("0.33")), (3, Q("0.19"))]:
        # Bound the radius moment norm before the convolution by 0.322.
        upper = Q("0.322")
        assert radial < upper**2
        assert (upper + radius)**2 < multiplicity * (limit*dilation*retained)**2


def wave_norms(frequency_width):
    """Envelope, oscillatory and Fourier estimates with k*rho >= 2000."""
    c = Q("0.70")
    g = Q("2.75")
    assert 1 - g / frequency_width > 2*c**2
    for magnitude, derivative, bound in [
            (g, 64, Q("1.96")),
            (Q("0.19"), g, Q("0.135")),
            (Q("0.33"), 1+g, Q("0.235"))]:
        assert magnitude**2 + magnitude*derivative/frequency_width < 2*bound**2
    d = Q(8, frequency_width)
    assert (1+d)**6-1 < Q("0.04") * c
    assert Q("1.96") + 8*((1+d)**4-1) < 3*c
    residual = Q("0.025")
    assert (1+d)**5 - 1 + d*(1+d)**4 < residual
    assert Q("0.135") + residual < c * Q("0.23")
    assert Q("0.235") + residual < c * Q("0.38")


def verify():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled")
    root_k = 1000
    k = root_k**2
    rho = Q(2, root_k)
    envelope()
    wave_norms(k*rho)

    a = Q(1, k)
    b = 3/(k*rho)
    x, y = Q("0.23")*rho, Q("0.38")*rho
    p = (x**2 + b**2/16 + (rho**2/4 + Q(1, 16))*y**2
         + (rho**2 + rho/2)*a**2)
    parent = 10 - rho**2/40
    profile = Q("0.032")/root_k
    margin = profile*parent - (y**2/4 + 3*a + 5*a**2 + rho**2/800)
    assert margin > 0 and p < 4*margin**2

    # Use the elementary bounds 3.14 < pi < 22/7.
    assert Q("0.015") * 20 * Q(22, 7) * Q("1.04") < 1
    displacement = Q("0.016")/k
    assert 2 * Q("3.14") * k * parent * displacement > 1
    centered_range = 1400
    assert Q("1.415")**2 > 2
    range_term = Q("54.1") / 10**6
    assert (1+Q("1.415")) * centered_range * displacement < range_term
    total = Q(1, 10**5) + profile + range_term
    assert total == Q("96.1") / 10**6 < Q(1, 10**4)
    assert total < Q(7, 320)

    # The signal floor and spectral factor are certified in checks/cone.py.
    cosh = 36 * 10**9
    assert sum(Q(25**(2*j), factorial(2*j)) for j in range(61)) > cosh
    factor = (Q("104.3") / 10**6 - total)*cosh*Q(20, 21)
    assert factor > 280000
    assert 280000**2 == 784*10**8 == centered_range**2 * 4*10**4
    print("Finite carrier   k=1000000    profile < 32/1000000    "
          "total error < 1/10000    J_f > 40000")


if __name__ == "__main__":
    verify()
