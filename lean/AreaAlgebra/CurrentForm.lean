import AreaAlgebra.CurrentLocality

/-!
# The vector distribution of a local current commutator

In Appendix H.1 the tests form a non-unital algebra. A local unit serves
as a compact cutoff. We work over the reals, including for a complex
Hilbert target equipped with its underlying real normed-space structure.
No continuity of an as-yet unidentified distribution is assumed.
-/

open Filter Topology
namespace AreaAlgebra.CurrentForm
open CurrentLocality

variable {E H : Type*} [NonUnitalCommRing E] [Module ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {X d : Module.End ℝ E} {C B : E →ₗ[ℝ] E →ₗ[ℝ] H}

/-- One compact cutoff may be used for any two tests. -/
def LocalUnits (E : Type*) [NonUnitalCommRing E] : Prop :=
  ∀ f g : E, ∃ k : E, f * k = f ∧ g * k = g

/-- A form balanced for test multipliers takes the same value at any
two cutoffs that act as the identity on the second argument. -/
theorem cutoffIndependent (bal : ∀ a f g, B (a*f) g = B f (a*g))
    {f k l : E} (hk : f*k = f) (hl : f*l = f) : B k f = B l f := by
  have x := bal l k f
  have y := bal k l f
  rw [mul_comm l f, hl, mul_comm l k] at x
  rw [mul_comm k f, hk] at y
  exact x.symm.trans y

/-- With common cutoffs, a balanced form descends through multiplication
to a real linear map. The tests need no global identity element. -/
theorem linearFactor (units : LocalUnits E) (bal : ∀ a f g, B (a*f) g = B f (a*g)) :
    ∃ D : E →ₗ[ℝ] H, ∀ f g, B f g = D (f*g) := by
  choose χ hχ using fun f ↦ (units f f).imp fun _ h ↦ h.1
  let F : E → H := fun f ↦ B (χ f) f
  have useCut {f k : E} (hk : f*k = f) : F f = B k f :=
    cutoffIndependent bal (hχ f) hk
  let D : E →ₗ[ℝ] H :=
    { toFun := F
      map_add' := by
        intro f g
        obtain ⟨k,hf,hg⟩ := units f g
        have h : (f + g)*k = f + g := by rw [add_mul, hf, hg]
        rw [useCut h, useCut hf, useCut hg, map_add]
      map_smul' := by
        intro r f
        obtain ⟨k,hf,hg⟩ := units f (r • f)
        rw [useCut hg, useCut hf, map_smul]
        rfl }
  refine ⟨D, fun f g ↦ ?_⟩
  have h : (f*g)*χ f = f*g := by rw [mul_right_comm, hχ]
  change B f g = F (f*g)
  rw [useCut h, ← bal, hχ]

/-- Coordinates and differentiation enter only via the two rules
for moving the coordinate across a product and past a derivative. -/
structure Coordinates (X d : Module.End ℝ E) : Prop where
  units : LocalUnits E
  product : ∀ f, d (X f) = f + X (d f)
  coord : ∀ f g, X f * g = f * X g

/-- The brackets span the test algebra. Two brackets recover twice any
test by inserting a local unit into the differentiated coordinate identity. -/
theorem bracketExt (rules : Coordinates X d) {D F : E →ₗ[ℝ] H}
    (eq : ∀ f g, D (f * d g - d f * g) = F (f * d g - d f * g)) : D = F := by
  ext f
  obtain ⟨k,hk,_⟩ := rules.units f f
  have e : D (f*k + f*k) = F (f*k + f*k) := by
    rw [← derivative d X rules.product rules.coord, map_sub D, map_sub F, eq, eq]
  rw [hk, ← two_smul ℝ, map_smul, map_smul] at e
  exact (smul_right_injective H (two_ne_zero : (2 : ℝ) ≠ 0)) e

/-- Affine covariance of the commutator passes uniquely to the
distribution. For a dilation the action V includes the inverse scale. -/
theorem covariant (rules : Coordinates X d) {D : E →ₗ[ℝ] H}
    (repr : ∀ f g, C f g = D (f * d g - d f * g))
    (T : E → E) (V : Module.End ℝ E) (U : Module.End ℝ H)
    (action : ∀ f g, T f * d (T g) - d (T f) * T g = V (f * d g - d f * g))
    (cov : ∀ f g, C (T f) (T g) = U (C f g)) (k : E) :
    D (V k) = U (D k) := by
  have eq : D.comp V = U.comp D := by
    refine bracketExt rules fun f g ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← action, ← repr, ← repr, cov]
  exact LinearMap.congr_fun eq k

/-- A limit tested against each fixed second argument. -/
def Tested (C : E →ₗ[ℝ] E →ₗ[ℝ] H) (u : ℕ → E) (f : E) : Prop :=
  ∀ y, Tendsto (fun n ↦ C (u n) y) atTop (𝓝 (C f y))

/-- Only four tested limits of the original form enter. For smooth
compact tests these follow from local polynomial approximation in C²
and the first-derivative bound on C. -/
structure JetLimit (X d : Module.End ℝ E) (C : E →ₗ[ℝ] E →ₗ[ℝ] H)
    (u : ℕ → E) (f : E) : Prop where
  value : Tested C u f
  coord : Tested C (fun n ↦ X (u n)) (X f)
  deriv : Tested C (fun n ↦ d (u n)) (d f)
  coordDeriv : Tested C (fun n ↦ X (d (u n))) (X (d f))

/-- Polynomial multipliers have shared coefficients for both tests. -/
noncomputable def polynomial (X : Module.End ℝ E)
    (a : ℕ → ℕ → ℝ) (s : ℕ → Finset ℕ) (f : E) (n : ℕ) : E :=
  ∑ i ∈ s n, a n i • ((X^i) f)

def Approximation (X d : Module.End ℝ E) (C : E →ₗ[ℝ] E →ₗ[ℝ] H) : Prop :=
  ∀ b f g : E, ∃ (a : ℕ → ℕ → ℝ) (s : ℕ → Finset ℕ),
    JetLimit X d C (polynomial X a s f) (b*f) ∧
    JetLimit X d C (polynomial X a s g) (b*g)

/-- Transfer the coordinate identity to smooth multipliers for either
a symmetric or a skew form, by taking the same limit from both sides. -/
theorem balanced (approx : Approximation X d C) (σ : ℝ)
    (swap : ∀ f g, B f g = σ • B g f)
    (coord : ∀ f g, B (X f) g = B f (X g))
    (lim : ∀ u f, JetLimit X d C u f → Tested B u f)
    (b f g : E) : B (b*f) g = B f (b*g) := by
  obtain ⟨a,s,hf,hg⟩ := approx b f g
  have left := lim _ _ hf g
  have right := (lim _ _ hg f).const_smul σ
  rw [← swap f (b*g)] at right
  refine tendsto_nhds_unique left (right.congr' (Eventually.of_forall fun n ↦ ?_))
  rw [← swap f (polynomial X a s g n)]
  simp only [polynomial, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    powers X B coord]

/-- Half the first coordinate difference. -/
noncomputable def first (X : Module.End ℝ E) (C : E →ₗ[ℝ] E →ₗ[ℝ] H) :
    E →ₗ[ℝ] E →ₗ[ℝ] H := (2 : ℝ)⁻¹ • move X C

theorem first_apply (X : Module.End ℝ E) (C : E →ₗ[ℝ] E →ₗ[ℝ] H) (f g : E) :
    first X C f g = (2 : ℝ)⁻¹ • (C f (X g) - C (X f) g) := rfl

theorem firstTested {u : ℕ → E} {f : E}
    (hu : Tested C u f) (hx : Tested C (fun n ↦ X (u n)) (X f)) :
    Tested (first X C) u f := by
  intro y
  exact ((hu (X y)).sub (hx y)).const_smul (2 : ℝ)⁻¹

/-- Subtracting the differentiated first difference costs one more
derivative in the approximation argument. -/
theorem remainderTested {u : ℕ → E} {f : E} (h : JetLimit X d C u f) :
    Tested (C - move d (first X C)) u f := by
  intro y
  exact (h.value y).sub ((firstTested h.value h.coord (d y)).sub
    (firstTested h.deriv h.coordDeriv y))

theorem firstSymmetric (X : Module.End ℝ E) (alt : ∀ f g, C f g = - C g f)
    (f g : E) : first X C f g = first X C g f := by
  rw [first_apply, first_apply, alt f (X g), alt (X f) g]
  congr 1
  abel

/-- Subtracting the differentiated form cancels the entire first
coordinate difference. Neither commutativity of the fields nor a
prior classification of distributions supported on the diagonal is used. -/
theorem remainderCoordinate (product : ∀ f, d (X f) = f + X (d f))
    (coord : ∀ f g, first X C (X f) g = first X C f (X g))
    (f g : E) :
    (C - move d (first X C)) (X f) g = (C - move d (first X C)) f (X g) := by
  have twice : first X C f g + first X C f g = C f (X g) - C (X f) g := by
    rw [← two_smul ℝ, first_apply, smul_inv_smul₀ two_ne_zero]
  simp only [LinearMap.sub_apply, evaluate, product, map_add, LinearMap.add_apply, coord]
  exact sub_eq_zero.mp (by
    calc
      _ = (first X C f g + first X C f g) - (C f (X g) - C (X f) g) := by abel
      _ = 0 := sub_eq_zero.mpr twice)

/-- The coordinate cancellation, tested convergence and local units
identify the full form with a unique linear map acting on brackets. -/
theorem decomposeOfCoordinate (rules : Coordinates X d) (approx : Approximation X d C)
    (alt : ∀ f g, C f g = - C g f) (zero : ∀ f g, move X (move X C) f g = 0) :
    ∃! D : E →ₗ[ℝ] H, ∀ f g, C f g = D (f * d g - d f * g) := by
  have sym := firstSymmetric X alt
  have coord (f g : E) : first X C (X f) g = first X C f (X g) := by
    have e := zero f g
    rw [evaluate] at e
    simp only [first, LinearMap.smul_apply, sub_eq_zero.mp e]
  have bal := balanced approx 1 (B := first X C)
    (fun f g ↦ by rw [one_smul, sym f g]) coord (fun _ _ h ↦ firstTested h.value h.coord)
  obtain ⟨D,prod⟩ := linearFactor rules.units bal
  let R := C - move d (first X C)
  have skew (f g : E) : R f g = - R g f := by
    simp only [R, LinearMap.sub_apply, evaluate]
    rw [alt f g, sym f (d g), sym (d f) g]
    abel
  have rb := balanced approx (-1) (B := R)
    (fun f g ↦ by rw [neg_one_smul, skew f g]) (remainderCoordinate rules.product coord)
    (fun _ _ h ↦ remainderTested h)
  have repr (f g : E) : C f g = D (f * d g - d f * g) := by
    have h := remainder (fun a b ↦ R a b) rules.units rb skew f g
    change C f g - (first X C f (d g) - first X C (d f) g) = 0 at h
    rw [sub_eq_zero.mp h, prod, prod, map_sub]
  exact ⟨D, repr, fun _ h ↦ bracketExt rules (fun f g ↦ (h f g).symm.trans (repr f g))⟩

/-- Size of one localized test around an overlap point. On mesh 1/n
take r = 1/√n. The two scale factors cancel in the commutator bound. -/
def CellSize (d L : Module.End ℝ E) (q : E → ℝ) (A r : ℝ) (n : ℕ) (u : E) : Prop :=
  ∀ i : ℕ, i ≤ 2 →
    q ((L^i) u) ≤ A*r/(n:ℝ)^i ∧ q (d ((L^i) u)) ≤ A/r/(n:ℝ)^i

/-- The two partitions have O(n) overlapping pairs. Only the test
seminorms, not the commutator values, are bounded on an overlap. -/
def Meshes (X d : Module.End ℝ E) (apart : E → E → Prop) (q : E → ℝ) : Prop :=
  ∀ f g : E, ∃ M A : ℝ, ∀ n : ℕ, 0 < n →
    ∃ (I J : Finset ℕ) (u v : ℕ → E) (s : Finset (ℕ × ℕ)),
      (∑ i ∈ I, u i) = f ∧ (∑ j ∈ J, v j) = g ∧
      s ⊆ I ×ˢ J ∧ (s.card : ℝ) ≤ M*n ∧
      (∀ p ∈ I ×ˢ J, p ∉ s → apart (u p.1) (v p.2)) ∧
      (∀ p ∈ s, ∃ a r : ℝ, 0 < r ∧
        CellSize d (X - a • 1) q A r n (u p.1) ∧ CellSize d (X - a • 1) q A r n (v p.2))

/-- The analytic inputs for the reduction. Apartness is stable under
the coordinate multiplier. The first-derivative estimate is global,
while the constants for the localized tests may depend on the pair. -/
structure TestData (X d : Module.End ℝ E) (C : E →ₗ[ℝ] E →ₗ[ℝ] H)
    (apart : E → E → Prop) : Prop extends Coordinates X d where
  approx : Approximation X d C
  stable : ∀ f g, apart f g → apart (X f) g ∧ apart f (X g)
  bound : ∃ (q : E → ℝ) (K : ℝ), (∀ f, 0 ≤ q f) ∧ 0 ≤ K ∧
    (∀ f g, ‖C f g‖ ≤ K * (q f * q (d g) + q (d f) * q g)) ∧ Meshes X d apart q

/-- All three placements of the two centered coordinate factors have
the same inverse-square gain, from the opposite derivative scalings. -/
theorem cellEstimate {q : E → ℝ} {K A r : ℝ} {n : ℕ} {u v : E} {L : Module.End ℝ E}
    (hq : ∀ f, 0 ≤ q f) (hK : 0 ≤ K)
    (est : ∀ f g, ‖C f g‖ ≤ K * (q f * q (d g) + q (d f) * q g))
    (hn : 0 < n) (hr : 0 < r) (hu : CellSize d L q A r n u) (hv : CellSize d L q A r n v)
    (i j : ℕ) (h : i + j = 2) :
    ‖C ((L^i) u) ((L^j) v)‖ ≤ 2*K*A^2/(n:ℝ)^2 := by
  obtain ⟨ui,di⟩ := hu i (by omega)
  obtain ⟨vj,dj⟩ := hv j (by omega)
  refine (est _ _).trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul ui dj (hq _) ((hq _).trans ui))
    (mul_le_mul di vj (hq _) ((hq _).trans di))) hK).trans ?_)
  apply le_of_eq
  have hp : (n:ℝ)^2 = (n:ℝ)^i * (n:ℝ)^j := by rw [← pow_add, h]
  rw [hp]
  field_simp
  ring

variable {apart : E → E → Prop}

/-- Locality eliminates every pair outside the overlap set. The cell
estimate and the finite-mesh argument then prove equation (223). -/
theorem coordinateZero (data : TestData X d C apart)
    (disjoint : ∀ f g, apart f g → C f g = 0) (f g : E) :
    move X (move X C) f g = 0 := by
  obtain ⟨q,K,hq,hK,est,meshes⟩ := data.bound
  obtain ⟨M,A,mesh⟩ := meshes f g
  refine cancellation X C f g (M := M) (K := 2*K*A^2) (by positivity) ?_
  intro n hn
  obtain ⟨I,J,u,v,s,hf,hg,sub,card,outside,inside⟩ := mesh n hn
  refine ⟨I,J,u,v,s,hf,hg,sub,card,?_,?_⟩
  · intro p hp h
    obtain ⟨left,right⟩ := data.stable _ _ (outside p hp h)
    obtain ⟨ll,lr⟩ := data.stable _ _ left
    have rr := (data.stable _ _ right).2
    simp only [evaluate, disjoint _ _ ll, disjoint _ _ lr, disjoint _ _ rr, sub_self]
  · intro p hp
    obtain ⟨a,r,hr,hu,hv⟩ := inside p hp
    have he := cellEstimate hq hK est hn hr hu hv
    refine ⟨a, ?_⟩
    simpa only [pow_two, pow_one, pow_zero, Module.End.one_apply, Module.End.mul_apply] using
      And.intro (he 2 0 rfl) (And.intro (he 1 1 rfl) (he 0 2 rfl))

/-- From locality, mesh estimates and multiplier approximation to the
unique vector distribution of the vacuum commutator in Lemma 48. -/
theorem decompose (data : TestData X d C apart)
    (alt : ∀ f g, C f g = - C g f)
    (disjoint : ∀ f g, apart f g → C f g = 0) :
    ∃! D : E →ₗ[ℝ] H, ∀ f g, C f g = D (f * d g - d f * g) :=
  decomposeOfCoordinate data.toCoordinates data.approx alt (coordinateZero data disjoint)

/-- The two ordered products are controlled by an energy term and a
creation term. Cauchy–Schwarz bounds the square of the latter's weight.
The resulting commutator estimate uses only q and its first derivative. -/
theorem energyBound {q a : E → ℝ} {Y : E → E → H}
    (hq : ∀ f, 0 ≤ q f) (ha : ∀ f, 0 ≤ a f)
    (weight : ∀ f, a f ^ 2 ≤ q f * q (d f))
    (ordered : ∀ f g, ‖Y f g‖ ≤ 2*q f*q (d g) + a f*a g)
    (comm : ∀ f g, C f g = Y f g - Y g f) (f g : E) :
    ‖C f g‖ ≤ 3 * (q f * q (d g) + q (d f) * q g) := by
  have pair : 2*a f*a g ≤ q f*q (d g) + q (d f)*q g := by
    have hh := mul_le_mul (weight f) (weight g) (sq_nonneg _) (mul_nonneg (hq f) (hq _))
    apply (sq_le_sq₀ (mul_nonneg (mul_nonneg (by norm_num) (ha f)) (ha g))
      (add_nonneg (mul_nonneg (hq _) (hq _)) (mul_nonneg (hq _) (hq _)))).mp
    linarith only [hh, sq_nonneg (q f*q (d g) - q (d f)*q g)]
  rw [comm]
  refine (norm_sub_le _ _).trans ((add_le_add (ordered f g) (ordered g f)).trans ?_)
  linarith only [pair]

/-- First-order convergence in the test seminorm. -/
def GraphLimit (q : E → ℝ) (d : Module.End ℝ E) (u : ℕ → E) (f : E) : Prop :=
  Tendsto (fun n ↦ q (u n - f)) atTop (𝓝 0) ∧
  Tendsto (fun n ↦ q (d (u n - f))) atTop (𝓝 0)

theorem testedOfBound {q : E → ℝ} {K : ℝ} {u : ℕ → E} {f : E}
    (est : ∀ f g, ‖C f g‖ ≤ K * (q f * q (d g) + q (d f) * q g))
    (lim : GraphLimit q d u f) : Tested C u f := by
  intro y
  have z := ((lim.1.mul_const (q (d y))).add (lim.2.mul_const (q y))).const_mul K
  simp only [zero_mul, add_zero, mul_zero] at z
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) z)
  simpa only [map_sub, LinearMap.sub_apply] using est (u n - f) y

/-- It suffices to approximate polynomially in four first-order test
seminorms, independent of the form. This requires at most two derivatives. -/
def PolynomialLimits (q : E → ℝ) (X d : Module.End ℝ E) : Prop :=
  ∀ b f g : E, ∃ (a : ℕ → ℕ → ℝ) (s : ℕ → Finset ℕ),
    ∀ v, v = f ∨ v = g → ∀ L : Module.End ℝ E, L = 1 ∨ L = X ∨ L = d ∨ L = X*d →
      GraphLimit q d (fun n ↦ L (polynomial X a s v n)) (L (b*v))

/-- Separate the scalar test estimates from the vector-valued
commutator estimate. No polynomial limit for the vector form is an input. -/
theorem ofBounds (rules : Coordinates X d)
    (stable : ∀ f g, apart f g → apart (X f) g ∧ apart f (X g))
    {q : E → ℝ} {K : ℝ} (hq : ∀ f, 0 ≤ q f) (hK : 0 ≤ K)
    (est : ∀ f g, ‖C f g‖ ≤ K * (q f * q (d g) + q (d f) * q g))
    (mesh : Meshes X d apart q) (approx : PolynomialLimits q X d) :
    TestData X d C apart := by
  refine ⟨rules, ?_, stable, q, K, hq, hK, est, mesh⟩
  intro b f g
  obtain ⟨a,s,lim⟩ := approx b f g
  have jet (v : E) (h : v = f ∨ v = g) : JetLimit X d C (polynomial X a s v) (b*v) :=
    ⟨testedOfBound est (lim v h 1 (.inl rfl)),
     testedOfBound est (lim v h X (.inr (.inl rfl))),
     testedOfBound est (lim v h d (.inr (.inr (.inl rfl)))),
     testedOfBound est (lim v h (X*d) (.inr (.inr (.inr rfl))))⟩
  exact ⟨a,s,jet f (.inl rfl),jet g (.inr rfl)⟩

/-- Recover the distribution on a test by choosing any one cutoff
for it. This identity holds for every linear map representing C. -/
theorem atCutoff (rules : Coordinates X d) {D : E →ₗ[ℝ] H}
    (repr : ∀ f g, C f g = D (f * d g - d f * g))
    {f k : E} (hk : f*k = f) : D f = first X C f k := by
  rw [first_apply, repr, repr, ← map_sub, derivative d X rules.product rules.coord,
    hk, map_add, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]

/-- With a common compact cutoff, continuity of D follows directly
from the tested convergence of the two coordinate terms. -/
theorem cutoffLimit (rules : Coordinates X d) {D : E →ₗ[ℝ] H}
    (repr : ∀ f g, C f g = D (f * d g - d f * g))
    {u : ℕ → E} {f k : E} (hk : f*k = f) (hu : ∀ n, u n*k = u n)
    (lim : Tested C u f) (limX : Tested C (fun n ↦ X (u n)) (X f)) :
    Tendsto (fun n ↦ D (u n)) atTop (𝓝 (D f)) := by
  rw [atCutoff rules repr hk]
  exact (firstTested lim limX k).congr' (Eventually.of_forall fun n ↦
    (atCutoff rules repr (hu n)).symm)

/-- For a translation take r = 1. For a dilation take the reciprocal
scale. The Jacobian in the action on D follows from the chain rule. -/
theorem affine [IsScalarTower ℝ E E] (rules : Coordinates X d) {D : E →ₗ[ℝ] H}
    (repr : ∀ f g, C f g = D (f * d g - d f * g))
    (T : Module.End ℝ E) (U : Module.End ℝ H) (r : ℝ)
    (mul : ∀ f g, T (f*g) = T f*T g) (chain : ∀ f, d (T f) = r • T (d f))
    (cov : ∀ f g, C (T f) (T g) = U (C f g)) (k : E) :
    D (r • T k) = U (D k) := by
  refine covariant rules repr T (r • T) U ?_ cov k
  intro f g
  rw [chain, chain, mul_comm (T f), smul_mul_assoc, mul_comm (T (d g)),
    smul_mul_assoc, LinearMap.smul_apply, map_sub, mul, mul, smul_sub]

end AreaAlgebra.CurrentForm
