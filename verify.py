#!/usr/bin/env python3
"""Check the spacelike window, finite tests and both tables in the paper."""
from checks import cone, energy, examples, joint, packet_certificate, packet_identities
from checks import geodesic, nonlinear, orbit, pulses, radial, scan, stencil


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled")
    cone.verify()
    stencil.verify()
    geodesic.verify()
    nonlinear.verify()
    pulses.verify()
    orbit.verify()
    joint.verify()
    energy.verify()
    packet_identities.verify()
    packet_certificate.verify()
    scan.verify()
    radial.verify()
    examples.verify()
