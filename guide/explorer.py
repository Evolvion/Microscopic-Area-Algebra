"""Produce a static proof reader with stable source links and a searchable index."""
from html import escape as esc
from pathlib import Path
import re
import sys

from reader import require

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT / "lean"))
import replay

ROUTE = {
    "Stencil": ("Interpolation across the rim", "letter.html#scan-main", "Theorem 1",
        "Bound the clipped signal, the leakage on the cone and the exponential cost. The cardinal weights, contour shift and time law are derived in the paper."),
    "Window": ("The smooth test", "letter.html#sec-smooth", "Section 4.1",
        "A second test with a Gaussian window supports the finite sampling argument. Check its frequency gap, moment estimates and cost at a single scale."),
    "PacketRange": ("One finite packet", "letter.html#scan-main", "Theorem 1",
        "Bound the centered response for all equivalent coherent labels, combine the three errors and derive a necessary range at zero readout loss. The coherent expansion and recovery map are inputs."),
    "Recovery": ("One vector for all positions", "letter.html#scan-vector", "Lemma 2",
        "Descend from the variational tests to the span of the centered areas. Hilbert representation gives one vector for all tests. The recovery channel and its entropy inequality are inputs."),
    "Localization": ("Parent entropy", "letter.html#scan-packet", "Lemma 3",
        "Use two positivity tests and the small enclosing ball to bound the entropy error for a displaced packet. Pass to the normalized limits. The conformal representation and gravity are inputs."),
    "DirectLoss": ("Eliminating the variance", "letter.html#loss-direct", "Corollary 4",
        "Derive a local norm bound from the Weyl phase along a differentiable orbit. Compare the two frequencies, eliminate the variance and bound the variance in Planck units for two different error budgets."),
    "Carrier": ("An explicit gravitational packet", "letter.html#cert-packet", "Proposition 5",
        "Combine moment inequalities, envelope estimates and the rim correction to bound the profile and loss at carrier one million. Lean checks the surface cancellations and fourth-moment coefficients. The wave construction and differential identities are written inputs."),
    "Sampling": ("Finite amplitudes", "letter.html#scan-sample", "Proposition 6",
        "Optimize the Bernstein inequality at zero or positive variance. Combine the measured signal and recovered mean bounds, then prove a numerical implication at scale 1024."),
    "Spectrum": ("Spacelike corners", "letter.html#sec-spectrum", "Section 4",
        "An alternative Gaussian-localized test controls a general spacelike corner. Lean checks the scaled parabola, Gaussian leakage, integrated error and costs given the pairings."),
    "ConeTest": ("Continuous time and finite positions", "letter.html#tab-scan", "Table I",
        "Prove the spatial signal and calibration estimates, pass from coefficient bounds to the full cone and apply the finite-amplitude inequality to three or thirteen positions. The polynomial coefficient lists are checked separately in exact arithmetic."),
    "OneNat": ("One nat in the radiation", "letter.html#finite-nat", "Corollary 7",
        "Check the mixture bound after even and odd decomposition, the exponential moment estimate and the finite entropy loss from the recovery and signal inequalities."),
    "NestedCuts": ("A test of nested centers", "letter.html#micro-nested", "Theorem 9",
        "Bound the radial strip, pass to the first energy moment and remove zero frequency from the signed test. The vacuum representation and the identification of the physical operators are inputs."),
    "Geodesic": ("Resolving a geodesic length", "letter.html#ads-main", "Theorem 10",
        "Differentiate the averaged lapse, derive the overlap identity, control the commutator at finite time and prove the optimal slope in energy space. The identification with the boundary stress tensor and localization of the approximants are written inputs."),
    "Crossing": ("Which intervals contribute?", "letter.html#ads-cross", "Equation (56)",
        "Check the endpoint order, reduce the lapse pairing to the crossing kernel, and integrate the exact expression away from coincident endpoints. The stress pairing and the classical bracket are written inputs."),
    "SecondVariation": ("A second derivative of length", "letter.html#curve-target", "Equation (59)",
        "Check the Schwarzian cancellation, the identity for the Green kernel, the log derivatives of the chord and strict positivity. The flow, the chord equation and the stress transformation law are written inputs."),
    "InverseEnergy": ("Controlling low translation energies", "letter.html#curve-inverse", "Equation (64)",
        "Derive the finite translation form bound from adjacent rotation levels, its dual inequality and bounds on the scaled projection norm. The Virasoro representation, spectral limit and stress estimates are written inputs."),
    "TwoOrders": ("Measuring two orders of the response", "letter.html#curve-main", "Theorem 11",
        "Prove the sharp infimum and the strict extra cost from orthogonality, a local energy bound and dense approximants. Check the least norm for a finite Gram system. The physical realization and independence of the pulses are written proofs."),
    "WardBlocks": ("From the four-point function to the norm", "letter.html#all-ward", "Equation (209)",
        "Differentiate the rational function through three Casimir steps and check the conformal block recurrence. The four-point function and the physical meaning of its block coefficients are inputs."),
    "GreenHankel": ("The radial equation for a squared Green kernel", "letter.html#all-bessel", "Equation (211)",
        "Check the interval vector field, angular derivatives, radial equation, corner scaling and normalization. Fourier transformation, Jacobi completeness and the Hankel isometry are written steps."),
    "StressSeries": ("The finite central charge correction", "letter.html#all-weights", "Equation (68)",
        "Prove the norm ratio from the coefficients, the angular weights, summability, truncation bounds and the additive large-charge limit. The calculation of the block coefficients and radial norm is in Appendix G."),
    "ChargeExpansion": ("The first inverse-charge correction", "letter.html#all-bounds", "Equation (70)",
        "Sum the first angular moment using partial fractions and the Basel sum. Prove the two finite-charge bounds, the error estimate and the coefficient of 1/c in the limiting price. The sector weights come from the preceding stress calculation."),
    "ExteriorPairs": ("What the exterior pulses determine", "letter.html#all-dual", "Equation (214)",
        "Use reality and polarization to extend diagonal measurements to the closed complex span. Check the product weight and relative error estimates. Reality, exterior smoothness and density for the stress representation are written inputs."),
    "UniformPulses": ("One readout for infinitely many tests", "letter.html#all-tests", "Equation (67)",
        "Prove the exact minimum and the limit for bounded realizations from visibility of the target, uniformly bounded tests, the slope bound and energy approximation. The physical inputs are established in the article."),
    "PulseOptimum": ("Add the costs of all stress sectors", "letter.html#all-main", "Theorem 12",
        "Sum the orthogonal sectors in the completed Hilbert space and prove the exact squared norm and the limiting infimum. The single-sector norms, separation, bounds on the tests and local approximations are inputs."),
    "PulseLimits": ("Two orders of the resolution limits", "letter.html#all-limits", "Equation (71)",
        "Check the kernel inequalities, width estimate, strict tolerance margin and limiting gap given the fixed-width law and the bounds from using two radial profiles. Integration and the physical realization are written steps."),
    "PulseProjection": ("Computing the cost of a smooth pulse", "letter.html#all-smooth", "Equation (218)",
        "Check the inversion cancellation, source coefficients and sector norm. Derive the affine dependence on reciprocal charge and the price from the convergent projection series. The local moment characterization and its Fourier argument are written inputs."),
    "PulseEndpoint": ("A single exterior point", "letter.html#all-point", "Equation (220)",
        "Check the entropy Hessian from the interval formula, the change of variables, primitive, cubic projection at infinity and price factors. The diagonal restriction and the point limit of the functionals are written steps."),
    "BracketRecovery": ("Finite length from nested measurements", "letter.html#br-main", "Proposition 13",
        "Factor the classical cross ratio, check the exact weighted average and bound the errors in the recovered length. The classical Poisson bracket, symmetry of the measure and smooth Taylor bounds are inputs."),
    "CurrentExample": ("A concrete current and its vacuum commutator", "letter.html#orb-current", "Equation (221)",
        "Exhibit a countable packet basis and a dense domain with no net inputs. Apply the real current twice to the vacuum. The pair parts cancel exactly in the commutator and the scalar is 2πi times the test pairing."),
    "CurrentDense": ("A dense domain in the free model", "letter.html#orb-domain", "Equation (222)",
        "Construct the finite-energy form domain from removal rows. Every finite occupation combination belongs to it. The field on a smooth invariant domain restricts the same operator."),
    "CurrentPhysical": ("The vacuum current survives projection", "letter.html#orb-compression", "Lemma 48",
        "Given the affine, energy, Weyl and stress assumptions, a single derivative supplies the fixed vector. Lean then proves that the stress projection fixes the current and acts as the identity on the full occupation space."),
    "CurrentDual": ("From cyclicity to the interval dual", "letter.html#orb-dual", "Corollary 49",
        "Given the net assumptions, surjectivity transfers commutation from the restricted net. Bounded locality, generation and duality give both half-lines. Strong additivity at infinity identifies the interval dual."),
    "CurrentSector": ("One stress vector suffices", "letter.html#orb-saturation", "Equation (225)",
        "Show that the discrepancy in a normalized single has no vacuum or single component. A creation then has no overlap with single or pair probes. Only the single coefficient of the fixed vector is amplified."),
    "CurrentDirect": ("Normalizing the compressed creators", "letter.html#orb-compression", "Lemma 48",
        "Use affine irreducibility to determine the level from a fixed vector. Identify the compressed creators by their actual matrix elements and force the level to be one."),
    "CurrentWords": ("Building all occupation vectors", "letter.html#orb-dual", "Corollary 49",
        "Commute annihilators through one new creator. Equality of norms under projection gives equality of words, then density gives cyclicity."),
    "CurrentFock": ("The occupation Hilbert space", "letter.html#orb-current", "Equation (221)",
        "Define the full square-summable space of occupations. The common mode domain supports every finite string of coordinate creations and annihilations."),
    "CurrentBoson": ("The oscillator algebra", "letter.html#orb-wick", "Equation (224)",
        "Reindex the inner product to obtain adjunction. Compute the commutator including occupation zero. Every occupation basis vector is a creation word up to scale."),
    "CurrentParticle": ("Embedding the one-particle space", "letter.html#orb-compression", "Lemma 48",
        "Use an orthonormal basis to embed packets isometrically. Separate a vector supported on the first two sectors and approximate its components by finite probes."),
    "CurrentMomentum": ("Translation and dilation on positive momentum", "letter.html#orb-compression", "Lemma 48",
        "Realize the positive ray in the full Fourier line. Prove unitarity, the square-root Jacobian and irreducibility of the affine action."),
    "CurrentPacket": ("The current on the vacuum", "letter.html#orb-current", "Equation (221)",
        "Compute the norm and antisymmetric pairing of the positive-frequency packets. A derivative packet of a nonzero compact real test cannot vanish."),
    "CurrentBasis": ("A basis of positive-frequency tests", "letter.html#orb-wick", "Equation (224)",
        "Use the affine orbit of a smooth packet in a compact momentum band and Gram–Schmidt. Inverse Fourier transformation produces Schwartz tests for a countable orthonormal basis."),
    "CurrentQuadrature": ("The two real parts of a creator", "letter.html#orb-wick", "Equation (224)",
        "Fourier reflection and positive support give coefficients 1/2 and −i/2 for the real and imaginary tests. The proof includes existence of such a basis."),
    "CurrentFinite": ("Arbitrarily many modes at fixed particle number", "letter.html#orb-domain", "Equation (222)",
        "Reindex occupation sums. A state of bounded particle number lies in the common mode domain, including superpositions across infinitely many modes."),
    "CurrentTruncation": ("Removing a particle before taking limits", "letter.html#orb-domain", "Equation (222)",
        "At fixed particle cutoff, bound the sum of squared annihilation norms by particle number. This gives absolute convergence for square-summable smearings."),
    "CurrentSmearing": ("The full field norm from annihilation", "letter.html#orb-domain", "Equation (222)",
        "Sum the finite oscillator identity and remove the mode cutoff. A large enough particle cutoff preserves any fixed finite set of output coordinates."),
    "CurrentRemoval": ("Energy of a removed particle", "letter.html#orb-domain", "Equation (222)",
        "Construct the wave function for each remaining occupation. Move the square root of momentum to that particle and apply Cauchy–Schwarz in the energy form."),
    "CurrentOperator": ("Constructing the real smeared field", "letter.html#orb-domain", "Equation (222)",
        "Build the current as an actual square-summable vector for every finite-energy input. Prove its estimate, linearity and independence of the representative of the energy form."),
    "CurrentTranslation": ("Differentiating a translated test", "letter.html#orb-domain", "Equation (222)",
        "Bound the difference quotient error by the second derivative in both Fourier norms. The bound also applies at unbounded momentum."),
    "CurrentSmooth": ("Translation derivatives in the graph norm", "letter.html#orb-domain", "Equation (222)",
        "Construct the smooth translation subspace. Show that the derivative of an orbit is a smooth orbit and that its difference quotient converges in the generator graph."),
    "CurrentInvariant": ("Invariance for all Schwartz tests", "letter.html#orb-domain", "Equation (222)",
        "Combine the two Fourier estimates with graph convergence to differentiate the field orbit. Induction proves invariance of the smooth domain."),
    "CurrentRealField": ("Recovering creation from real fields", "letter.html#orb-wick", "Equation (224)",
        "Use the occupation coefficients of real smearings to identify a positive-frequency smearing as a pure creator. Invariance puts the field domain inside the common mode domain."),
    "CurrentExcitation": ("Energy on the vacuum and under projection", "letter.html#orb-domain", "Equation (222)",
        "Differentiate the imaginary part of the current two-point function to recover π times the squared derivative norm. Orthogonal additivity gives form contraction."),
    "CurrentGraph": ("The normalization in the energy estimate", "letter.html#orb-domain", "Equation (222)",
        "Use Plancherel, the moment comparison and the form identity to obtain the graph bounds needed by the local commutator argument."),
    "CurrentZero": ("Only the vacuum has zero energy", "letter.html#orb-domain", "Equation (222)",
        "Zero energy forces every removed particle to vanish by positivity of momentum. Every nonempty occupation occurs in one of these rows."),
    "CurrentRestriction": ("The smooth domain in the sector", "letter.html#orb-domain", "Equation (222)",
        "Construct the compressed field on the inverse image of the ambient domain. Carry translation and dilation covariance and the energy estimates through the projection."),
    "CurrentNet": ("From bounded locality to the field data", "letter.html#orb-local", "Equation (223)",
        "Differentiate bounded Weyl covariance on fixed inputs. Derive the generator limits, vacuum line and estimates used for the compressed commutator."),
    "CurrentImplementation": ("The physical affine and Weyl inputs", "letter.html#orb-domain", "Equation (222)",
        "The affine action preserves smooth vectors and commutes with the projection. Weyl covariance gives the field law on the initial domain, then smooth invariance follows."),
    "CurrentModel": ("The fixed stress derivative", "letter.html#orb-saturation", "Equation (225)",
        "Differentiate the stress orbit only in Hilbert norm. Particle support gives a fixed vector in the first two free sectors without acting on it with a compressed field."),
    "CurrentLemma": ("An alternate proof using stress flows", "letter.html#orb-compression", "Lemma 48",
        "Use two stress derivatives and the ambient transformation law to obtain the projection identity. The direct proof in CurrentPhysical avoids these extra flow inputs."),
    "CurrentAffine": ("Positive momentum and irreducibility", "letter.html#orb-compression", "Lemma 48",
        "Show that a translation and dilation orbit spans the one-particle space. Fourier uniqueness, Fubini and a change of scale rule out a nonzero orthogonal vector given the momentum realization."),
    "CurrentLevel": ("A common projection factor", "letter.html#orb-compression", "Lemma 48",
        "Separate spectral values by continuous functions. Irreducibility forces the compressed Gram operator to be scalar. Derive positivity from a stress pairing and the equality case from the discarded norm."),
    "CurrentWeyl": ("Locality from bounded operators", "letter.html#orb-domain", "Equation (222)",
        "Use the half-line generators and duality to commute bounded compressions. Independent sine quotients give commuting generators on the smooth domain. Partition the supports to treat arbitrary disjoint tests."),
    "CurrentGround": ("An alternate vacuum-line criterion", "letter.html#orb-compression", "Lemma 48",
        "In the sector momentum model a single nonzero translation fixes only the vacuum line. All other wave functions would have to live on null hyperplanes."),
    "CurrentEnergy": ("The Fourier bound for the commutator", "letter.html#orb-domain", "Equation (222)",
        "Use Plancherel, differentiation and Cauchy–Schwarz to derive the first-order bound from the current graph estimates. The Fourier multiplier accounts for angular frequency."),
    "CurrentLocality": ("Cancellation on overlapping cells", "letter.html#orb-local", "Equation (223)",
        "Recenter each pair of meeting cells. Sum their quadratic errors and pass a coordinate multiplier between the slots of a bilinear form."),
    "CurrentForm": ("The distribution determined by locality", "letter.html#orb-local", "Equation (223)",
        "Construct a unique linear distribution from the alternating commutator. Derive independence of the cutoff, the differentiated product and covariance under affine maps."),
    "CurrentAverage": ("Comparing normalized bumps", "letter.html#orb-local", "Equation (223)",
        "Evaluate a smoothed test in two orders. The norm comparison and the parallelogram law make the images of all positive unit-mass bumps equal, so translations fix them."),
    "CurrentConvolution": ("Exchanging the convolution integrals", "letter.html#orb-local", "Equation (223)",
        "On fixed support, integrate the value and derivative together. A bounded real functional and integration by parts justify exchanging the two translated averages."),
    "CurrentTests": ("Smooth tests on the real line", "letter.html#orb-local", "Equation (223)",
        "Construct cutoffs, translations and shrinking densities on compact smooth functions. Check differentiation, products and generation by normalized bumps."),
    "CurrentCells": ("A finite smooth partition", "letter.html#orb-local", "Equation (223)",
        "Construct the localized tests by telescoping smooth steps. Check exact reconstruction, support, height, derivatives and the overlap count."),
    "CurrentCellBounds": ("Scaling on a single cell", "letter.html#orb-local", "Equation (223)",
        "Bound the first three coordinate powers of a localized test and their derivatives in the L² norm. The gain from recentering survives the cutoff derivative."),
    "CurrentPolynomial": ("Approximating the test multipliers", "letter.html#orb-local", "Equation (223)",
        "Approximate the second derivative on a compact interval and integrate twice. The reconstructed polynomials converge in every seminorm needed by the local form."),
    "CurrentVacuum": ("From a local form to a scalar operator", "letter.html#orb-compression", "Lemma 48",
        "Combine the actual mesh and polynomial estimates with the affine action. A weak identity with exterior operators and vacuum cyclicity extends the scalar commutator to the smooth domain."),
    "CurrentCoefficient": ("The sign of the central term", "letter.html#orb-current", "Equation (221)",
        "Reflect the reversed pairing to the negative half-line. With the stated vacuum wave function, Plancherel fixes the sign and factor 2πiη before saturation."),
    "CurrentCCR": ("Creation and annihilation", "letter.html#orb-wick", "Equation (224)",
        "Pass from real scalar commutators to complex modes one limit at a time. Compute the coefficient by testing on the vacuum."),
    "CurrentModes": ("Schwartz limits of compact tests", "letter.html#orb-wick", "Equation (224)",
        "Cut off a Schwartz function explicitly, including its derivative. The Fourier graph bound then gives strong convergence on each domain vector and the conjugate adjoint rule."),
    "CurrentPairs": ("Single and pair contractions", "letter.html#orb-wick", "Equation (224)",
        "Compute the direct and exchanged pairings and the orthogonality of the two sectors. Also check a projection-based comparison and the normalized finite-price bounds."),
    "CurrentRegular": ("Alternate proof, bounds along a smooth flow", "letter.html#orb-affine", "Equation (226)",
        "The smooth path gives estimates for the inverse map and the logarithmic shift. Derive bounds on transported free vectors from Plancherel and the one-current norm."),
    "CurrentProjected": ("Alternate proof, projecting the affine law", "letter.html#orb-affine", "Equation (226)",
        "Given the ambient transformation and reduction by the projection, derive the normalized compressed shift for both frequency signs."),
    "CurrentFlow": ("Alternate proof, identifying stress pairings", "letter.html#orb-affine", "Equation (226)",
        "Transfer the two-point function, the bounded annihilator quotients and the creation limits between the two representations. This gives the stress pairings on all probes."),
    "CurrentTransfer": ("Comparing norms by probe Gram matrices", "letter.html#orb-saturation", "Equation (225)",
        "Lift finite probe combinations with equal norm. A scalar inequality passes to the closed reference span, even on an incomplete domain."),
    "CurrentStress": ("Orthogonal sectors and norm comparison", "letter.html#orb-saturation", "Equation (225)",
        "The one-particle and pair sectors are orthogonal. Their squared norms force saturation. The module also contains the comparison with a second stress derivative used only by the alternate proof."),
    "CurrentCompression": ("The projection argument and sum rule", "letter.html#orb-saturation", "Equation (225)",
        "Check the alternative proof using two known stress projections and derive the exact mass sum from the normalized component norms."),
    "CurrentCyclicity": ("Closed spans and abstract net implications", "letter.html#orb-dual", "Corollary 49",
        "Pass orthogonality to the closed span. Also check a separate cyclicity argument using domain and density assumptions, and an abstract implication of circle duality and strong additivity."),
    "OrbitAnchor": ("One endpoint at infinity", "letter.html#orb-law", "Equation (76)",
        "Check the chiral normalization, projective invariance, composition law and derivative of the logarithm. The anomalous transformation law for the field is a written input."),
    "OrbitEnergy": ("The limiting price on the full orbit", "letter.html#orb-main", "Theorem 14",
        "Sum the energy over orthogonal components from their radial and current norms. Extend convergence from individual probes to their span, obtain the eventual lower bound and check attainability given strong approximants. Also derive the gap from the second-order price."),
    "OrbitFlux": ("Moving endpoints and wave energy", "letter.html#orb-graph", "Equation (234)",
        "Bound the speed of the center relative to the radius, check the wave conservation identity and flux inequality, then control the high-energy tail and the sum over weights. The trace integral and analytic Bessel estimates are written."),
    "OrbitTail": ("Controlling the short reference interval", "letter.html#sec-orblimit", "Appendix H.5",
        "Integrate the reference majorant on the positive half-line, bound the squared graph norm and sum the estimates over all sectors. Check the three pieces of the momentum tail at unit charge. The pointwise Bessel and Plancherel bounds are inputs."),
    "OrbitCayley": ("A self-adjoint extension in the local algebra", "letter.html#orb-cayley", "Equation (235)",
        "Given the initial Cayley map, reflection on its defects and projection comparison, construct a self-adjoint partial linear map. Prove that its graph extends the given action and is invariant under the commutant. The construction of the initial map and the type III comparison theorem are written inputs."),
    "OrbitDomain": ("A common domain for the limiting observable", "letter.html#orb-action", "Equation (236)",
        "Check the symmetric graph, closability and the Cayley fixed-vector condition. From a dense commutant orbit and vacuum tests, derive uniqueness of the limiting action and exclude bounded subsequences when target means are unbounded. The Cayley construction continues in OrbitCayley with projection comparison as an input."),
    "UnitCharge": ("The exceptional charge", "letter.html#orb-unit", "Equation (237)",
        "Check the mixed-current counting bound, the coefficient of the logarithm squared and the obstruction to finite total mass. The invariant sector realization and the conformal block expansion are inputs."),
    "VacuumNoise": ("The least vacuum variance", "letter.html#noise-main", "Corollary 15",
        "Derive the width bound on the logarithm, summability of the pair remainder and the full leading coefficient from a summable family of sector masses. The Legendre integral and the identification of the physical variance are written."),
    "SingletSeries": ("The mixed singlet coefficient", "letter.html#noise-mixed", "Equation (243)",
        "Prove the triangular sum and the layer recurrence, sum them in harmonic numbers and verify the constants after conversion to the line variable. Projection of the current pair and evaluation of the infinite remainder are written."),
    "NoiseProfile": ("Why the variance selects the arcsine law", "letter.html#noise-arc", "Equation (240)",
        "Derive the change of kernel variable and check curvature from the Legendre equation. Bound each mode by the log energy, sum the second moment and control the excess variance over all weights. The cosine expansion, weak convergence and smooth profile approximation are written."),
    "BinaryArea": ("Two areas with the same law", "letter.html#micro-binary", "Proposition 16",
        "Check the local probability response, binary entropy derivatives and quantitative loss. The localized oscillator projection and its coherent preparation are constructed in the paper."),
    "CutCode": ("Recovery and inclusion", "letter.html#code-main", "Theorem 17",
        "Check the controlled encoding and sector lifts, pinching, the projection distance from mode overlaps and the unit-ball gap. The local operator algebras and oscillator representation are supplied in the paper."),
    "DistanceBudget": ("Energy needed to see the gap", "letter.html#code-energy", "Equation (87)",
        "Optimize over approximants and finite-energy states. A common displaced state and a translated operator bound imply the inverse-square energy threshold. The field estimates are written inputs."),
    "JointReadout": ("The best commuting readouts", "letter.html#joint-main", "Corollary 18",
        "Prove the two qubit probability bounds, construct a joint measurement, dilate it to commuting effects and take the supremum over the supplied oscillator overlaps."),
    "UniversalBinary": ("The universal binary maximum", "letter.html#joint-universal", "Equation (92)",
        "Construct four positive outcomes for two arbitrary binary effects in a unital C*-algebra. Prove normalization, identify the marginals and bound their errors in every state."),
    "BandLower": ("Moments in the band lower bound", "letter.html#band-main", "Theorem 19",
        "Prove the cancellation at every degree, the compact primitive identity and its kernel mass. Differentiate the quadratic translation expression at all orders used in the lower bound."),
    "BandCost": ("The cost of a fixed frequency band", "letter.html#band-main", "Theorem 19",
        "Prove the two energy thresholds and the linear remainder in log cost from the rounded factorial estimates. The local entropy pairing and construction of the band waves are written proofs."),
    "EnergyCap": ("Energy and detector range", "letter.html#budget-main", "Theorem 20",
        "Control the fitted quadratic form, the cosine response and the summed range. Extrapolate the quadratic error under the stated bounds to obtain the asymptotic range floor. Local field estimates are inputs."),
    "Thermal": ("Length in the geometric thermal state", "letter.html#orb-kms", "Corollary 50",
        "Compute the squared chord under an exponential map, transfer both vector moments and derive the high-temperature limit after radial averaging. The local state identification and the comparison with the classical metric are written."),
    "MultiReadout": ("One readout for both sector labels", "letter.html#joint-many", "Theorem 51",
        "Prove the weighted complex Gram estimate, the joint trace inequality, the finite bound and the joint limit from the rotation and tail inputs. Check the uniform guessing bound in total variation. The physical recovery and displaced oscillator estimates are written."),
    "SectorBounds": ("Twelve labels exceed the binary maximum", "letter.html#joint-many", "Theorem 51",
        "Evaluate the integer recurrence and the admissible weights at displacement 1/√3. Pass from rank-one joint effects to the trace inequality and then to the infimum. Check the 12-, 13- and 14-label bounds directly. The oscillator realization and the two marginal tests are inputs."),
    "EnergyTrace": ("The fourth-power detector bound", "letter.html#budget-main", "Theorem 20",
        "Use a weighted covariance trace, bound the inverse mass correction and separate the last two polynomial degrees. Combine these estimates with the Fourier bounds to obtain the sufficient fourth power. The field projection and local estimates are inputs."),
    "TraceSharp": ("Why the comparison traces cost a fourth power", "letter.html#budget-main", "Theorem 20",
        "Use uniform Taylor approximation and reproduction to bound both fitted plane-wave norms from below. Integrate over a momentum shell to obtain the quadratic and quartic orders. The Fourier trace identities and shell substitution are inputs."),
    "Translated": ("Three spherical averages", "letter.html#scan-grid", "Theorem 21",
        "Compute the signed response and perturbation margin. Given the averaging bound, prove an inverse-resolution bound for the squared product of factor norms."),
    "Mixing": ("Dilution and slope", "letter.html#mix-rare", "Proposition 25",
        "The entropy balance and one-sided estimates imply the rare-mixture inequality. A separate limit and a two-sign test constrain the mixed coefficient."),
    "Transfer": ("Scalar bounds and sharpness", "letter.html#alg-inverse", "Proposition 28",
        "A unit row gives the linear loss and the sharp inverse inequality. Explicit equality cases show when the scalar estimate can be attained."),
    "Rows": ("Hilbert-space transfer", "letter.html#alg-transfer", "Equation (134)",
        "Pair an admissible row with its normalized output. If the second input bounds the output for every tangent, extend a contraction from its range."),
    "Defect": ("One row for every tangent", "letter.html#alg-theorem", "Theorem 27",
        "Starting from the joint norm budget, extend the map on attained pairs, minimize over a compact set of rows and prove the zero-defect criterion. The tangent metric is an input."),
    "Geometry": ("Reflections and lag estimates", "letter.html#par-local", "Theorem 31",
        "Use a propagation identity for two reflections. Prove the sampled cosine bound given the quadrature identities and the stability coefficient given the projection estimates. The last lemma checks the Bessel step in the variance test."),
    "Rigidity": ("One enclosing diamond", "letter.html#par-one", "Corollary 32",
        "The budgets, compatibility on the parent’s even data and propagation orthogonality force the child operator to vanish. Wave evolution and the vanishing properties of the magnetic surplus are inputs."),
    "Charges": ("Shared registers", "letter.html#th-prep", "Theorem 35",
        "Unique signed increments on an arbitrary finite inclusion order reproduce all required sums. The product identity tracks the charge and area responses."),
    "Population": ("Binary relative entropy", "letter.html#eq-q", "Equation (161)",
        "Prove strict positivity away from the reference population and the leading relative entropy coefficients for one bit, a pair and a finite family of pairs."),
    "Angular": ("Random angular cutoff", "letter.html#th-weight", "Theorem 36",
        "Prove the price-series criterion, construct the capped and infinite cutoff distributions, and bound the response remainder after Gaussian integration."),
    "Capacity": ("Cost of a prescribed shift", "letter.html#th-cost", "Lemma 39",
        "Optimize a variational bound for orthogonal increments. Check the effect of mixing profiles, a lower certificate and the elementary upper estimate with additive constant 3."),
    "RadialStep": ("Triangular sign tests", "letter.html#eq-step", "Equation (183)",
        "Prove the adjacent-row identity and sign implications from the recurrence and the tail comparison. The paper derives them from the radial lapse."),
    "Equalizer": ("Optimal variance allocation", "letter.html#th-equalizer", "Theorem 41",
        "The two positive certificate systems imply equal costs, optimality and uniqueness. A sum of squares measures the loss at other allocations."),
    "TwoRadii": ("Two charges", "letter.html#ex-two", "Example 44",
        "Prove matching lower bounds and explicit witnesses for both cost functions. The correlated lower bound holds in any real inner product space."),
    "Precision": ("Allowed measurement error", "letter.html#th-precision", "Theorem 45",
        "A common target first becomes possible at half error. Bound the total variation and the loss in summation by parts, and identify the coefficient from the tangency equation."),
    "Pair": ("Four outcomes", "letter.html#eq-factor4", "Equation (195)",
        "Evaluate the actual two-bit readout, its expectation, positivity and variance. The independent pairs have the same shift of the total charge as the original single bit."),
    "Readout": ("Finite-amplitude compensation", "letter.html#th-repair", "Proposition 46",
        "Multiply the response expansions with their cross terms. A strict quartic margin implies the branch inequality for sufficiently small nonzero amplitudes."),
    "Fluctuations": ("Fluctuations across depth bins", "letter.html#th-grouped", "Theorem 47",
        "Check the linear and exponential bounds under the stated moment assumptions, combine overlap inequalities and bound the grouped second moment. Probability estimates on the split score are supplied on paper."),
}


class Library:
    def __init__(self):
        graph,statements=replay.project()
        self.modules={}
        self.proofs={}
        self.count=len(statements)
        for tag in [*ROUTE, replay.PROJECT]:
            path=Path("lean")/(replay.PROJECT+".lean" if tag==replay.PROJECT else
                               f"{replay.PROJECT}/{tag}.lean")
            source=(ROOT/path).read_text().splitlines()
            decls={}
            ns=[]
            for n,line in enumerate(source,1):
                if line.startswith("namespace "):
                    ns.append(line.split()[1])
                elif line.startswith("end ") and ns and line.split()[1]==ns[-1]:
                    ns.pop()
                m=re.match(r"^(?:theorem|lemma) (\S+)",line)
                if m:
                    name=".".join([*ns[1:],m[1]])
                    slug=tag+"-L"+str(n)
                    self.proofs[tag+"."+name]=(slug,name)
                    decls[n]=name
            self.modules[tag]=(path,source,decls)
        require(len(self.modules)==len(graph) and len(self.proofs)==self.count,"Lean inventory mismatch")
        require({f"{replay.PROJECT}.{key}" for key in self.proofs} == statements,"Unregistered theorem")

    def target(self,key):
        if key in self.modules:
            return key,None
        require(key in self.proofs,"Unknown formal result "+key)
        return key.split(".")[0],self.proofs[key]

    def render(self,header,reader,coverage):
        nav,sections,options=[],[],[]
        # Use the same reviewed proof destinations as the article and coverage map.
        linked={}
        for key,(scope,lines) in coverage.items():
            label=reader.data[key]["label"]
            topic=reader.topics[key]
            if lines:
                destination="#"+topic["direct"][0]
                for line in lines:
                    linked.setdefault(line,[]).append(label)
            else:
                destination=reader.file+"#"+key
            hint="paper only" if scope=="Written" else scope.lower()
            options.append(f'<option value="{key}" data-href="{destination}" data-page="{reader.data[key]["page"]}" '
                           f'data-demo="{reader.data[key].get("demo","")}">{label} · {esc(topic["title"])} ({hint})</option>')
        version=(ROOT/"lean/lean-toolchain").read_text().strip().split(":v")[-1]
        for tag,(path,lines,decls) in self.modules.items():
            title,context,caption,summary=ROUTE.get(tag,("Library imports","lean/README.md",
                       "Proof guide","The umbrella module imports the source modules listed above."))
            key=context.partition("#")[2]
            reference=reader.data.get(key,{})
            if reference:
                require(caption==reference["label"], "Check article reference in "+tag)
            related=f'<a href="{context}">{esc(caption)} ↗</a>'
            if tag=="Mixing":
                related+=f'<a href="letter.html#mix-slope">{reader.data["mix-slope"]["label"]} ↗</a>'
            if key in {"orb-compression","orb-dual"}:
                related+='<a href="lean/ASSUMPTIONS.md">Physical assumptions ↗</a>'
            if "demo" in reference:
                related+=f'<a href="index.html#{reference["demo"]}">Interactive example ↗</a>'
            if "page" in reference:
                related+=f'<a href="{reader.pdf}#page={reference["page"]}">PDF p. {reference["page"]} ↗</a>'
            count=f'{len(decls)} result'+('' if len(decls)==1 else 's')
            nav.append(f'<div class="group"><a class="groupname" href="#{tag}">{esc(title)}</a>')
            sections.append(f'<section class="source" id="{tag}"><div class="summary">'
                            f'<p class="kicker">{esc(tag)}<span>{count}</span></p>'
                            f'<h2>{esc(title)}</h2><p>{esc(summary)}</p>'
                            f'<p class="links">{related}</p></div>'
                            f'<div class="filebar"><a href="{path}">{path.name} ↗</a>'
                            f'<span>{len(lines)} lines</span></div>'
                            f'<pre tabindex="0" aria-label="{tag} Lean source"><code>')
            depth=0
            for n,line in enumerate(lines,1):
                slug=tag+"-L"+str(n)
                comment=depth>0 or line.lstrip().startswith(("/-","--"))
                depth+=line.count("/-")-line.count("-/")
                kind="comment" if comment else "normal"
                if n in decls:
                    name=decls[n]
                    kind="declaration"
                    labels="|".join(linked.get(slug,[]))
                    nav.append(f'<a href="#{slug}" data-module="{tag}" data-results="{labels}">{esc(name)}</a>')
                code=esc(line) if comment else re.sub(
                    r"\b(theorem|def|structure|namespace|import|end|where|by|have|let|obtain|exact|apply|intro|inductive|abbrev|open|variable)\b",
                    r"<b>\1</b>",esc(line))
                sections.append(f'<span class="line {kind}" id="{slug}"><a tabindex="-1" aria-hidden="true" '
                                f'href="#{slug}" data-n="{n}"></a>{code}</span>\n')
            sections.append('</code></pre><a class="return" href="#scope">Back to the index ↑</a></section>')
            nav.append('</div>')
        top=f"""<main class="tg-wrap" id="content" tabindex="-1">
<section class="intro" id="scope">
<div><p class="kicker">Lean {esc(version)} <span>{len(ROUTE)} proof modules</span></p>
<h1>Lean proof explorer</h1>
<p>{len(coverage)} numbered results · {self.count:,} named theorems and lemmas</p></div>
<div class="jumpbox">
<form id="proof-jump" data-pdf="{reader.pdf}"><label for="paper-result">Jump to a numbered result</label>
<div><select id="paper-result">{''.join(options)}</select><button type="submit">Go</button></div></form>
<p class="links"><a href="lean/COVERAGE.md">Coverage map</a><a href="lean/ASSUMPTIONS.md">Assumptions</a><a href="#replay">Run the checks ↓</a></p>
</div></section>
<div class="proof-layout">
<nav class="index" aria-label="Proof index" id="proof-index">
<div class="filter">
<label for="find">Find a proof or module</label>
<input type="search" id="find" placeholder="Name, topic or Lemma 48" autocomplete="off">
<div class="filters"><label><input id="linked" type="checkbox"> Linked to numbered results</label>
<button id="reset" type="button">Reset</button></div>
<p role="status" id="total"></p></div>
<div id="matches">{''.join(nav)}</div></nav>
<div class="proof-text">
<div id="proof-tools" hidden>
<button type="button" id="wrap" aria-pressed="false">Wrap lines</button>
<button type="button" id="copy-link">Copy link</button>
</div>
<noscript><p>All modules are listed below. Use the proof index or your browser’s search to find a declaration.</p></noscript>"""
        end=f"""</div></div>
<section class="verification" id="replay">
<div>
<p class="kicker">Scope</p>
<h2>What is checked?</h2>
<p>The count includes helper lemmas. The <a href="lean/COVERAGE.md">coverage map</a> distinguishes reduced statements, individual steps, reused arguments and written proofs. The import module brings together the {len(self.modules)-1} proof modules.</p>
<p>The <a href="#CurrentExample-L170">free current</a> is constructed on a dense domain. The <a href="#CurrentPhysical-L85">projection result</a> for <a href="letter.html#orb-compression">Lemma 48</a> and the <a href="#CurrentDual-L108">interval identity</a> for <a href="letter.html#orb-dual">Corollary 49</a> require further <a href="lean/ASSUMPTIONS.md">representation and net data</a>. Lean does not construct all those inputs together.</p>
<p class="links"><a href="lean/README.md">Proof guide ↗</a><a href="lean/REPLAY.json">Verification record ↗</a></p>
<details><summary>Independent calculations</summary>
<p>Check <a href="checks/geodesic.py">the crossing integral</a>, <a href="checks/nonlinear.py">the nonlinear examples</a>, <a href="checks/pulses.py">the pulse costs</a>, <a href="checks/orbit.py">the orbit, thermal mean and variance</a>, <a href="checks/joint.py">the sector bounds</a>, <a href="checks/energy.py">the local detector estimates</a>, <a href="checks/stencil.py">the interpolation constants</a>, <a href="checks/packet_certificate.py">the packet estimates</a>, <a href="checks/cone.py">Table I</a> and <a href="checks/radial.py">Table II</a>.</p></details>
</div>
<div><p class="kicker">Verification</p><h2>Replay the proofs</h2>
<p>The <a href="lean/REPLAY.json">verification record</a> lists the toolchain, audit results and file hashes. From the repository root, compare the Lean inputs and companion PDF using Python alone.</p>
<pre tabindex="0"><code>python3 -B lean/replay.py --check-hashes</code></pre>
<p>To check the proofs, use the pinned toolchain and dependencies. This compiles a fresh source snapshot, audits every project declaration, runs the Lean kernel and compares the results with the saved record.</p>
<pre tabindex="0"><code>cd lean
lake exe cache get
python3 -B replay.py --verify-record -j 3</code></pre>
<p class="links"><a href="lean/Audit.lean">Audit.lean</a><a href="lean/replay.py">replay.py</a><a href="README.md">Reproduce the results</a></p></div></section>
</main><footer class="tg-wrap"><a href="#scope">Back to the beginning ↑</a><a href="index.html">Interactive guide</a></footer>
</body></html>"""
        return header+top+"".join(sections)+end
