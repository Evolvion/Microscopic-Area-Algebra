import AreaAlgebra.CurrentWeyl
import AreaAlgebra.CurrentConvolution
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Real compactly supported smooth tests in the current argument

The same test functions used for half-line locality carry the coordinate,
derivative and affine actions in the distribution argument. Enable the
pointwise non-unital ring structure with `open scoped AreaAlgebra.CurrentTests`.
-/

open Filter MeasureTheory Topology Set Metric

namespace AreaAlgebra.CurrentTests
open CurrentAverage

/-- Smooth real tests on the line, without a common compact support. -/
abbrev Line := CurrentWeyl.Test ℝ

noncomputable section

scoped instance : Mul Line where
  mul f g := ⟨(f : ℝ → ℝ) * (g : ℝ → ℝ), f.contDiff.mul g.contDiff,
    f.hasCompactSupport.mul_right, subset_univ _⟩

scoped instance : NonUnitalCommRing Line :=
  Function.Injective.nonUnitalCommRing (fun f : Line ↦ (f : ℝ → ℝ))
    DFunLike.coe_injective rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

theorem product_apply (f g : Line) (x : ℝ) : (f*g) x = f x * g x := rfl

scoped instance : IsScalarTower ℝ Line Line where
  smul_assoc a f g := TestFunction.ext fun x ↦ mul_assoc a (f x) (g x)

scoped instance : SMulCommClass ℝ Line Line where
  smul_comm a f g := TestFunction.ext fun x ↦ mul_left_comm a (f x) (g x)

/-- Multiplication by the (non-compact) coordinate preserves test support. -/
def X : Module.End ℝ Line where
  toFun f := ⟨id * (f : ℝ → ℝ), contDiff_id.mul f.contDiff,
    f.hasCompactSupport.mul_left, subset_univ _⟩
  map_add' f g := TestFunction.ext fun x ↦ mul_add x (f x) (g x)
  map_smul' a f := TestFunction.ext fun x ↦ mul_left_comm x a (f x)

theorem X_apply (f : Line) (x : ℝ) : X f x = x * f x := rfl

/-- Directional differentiation along 1 is ordinary differentiation. -/
def d : Module.End ℝ Line := (TestFunction.lineDerivCLM ℝ (1 : ℝ)).toLinearMap

theorem d_apply (f : Line) (x : ℝ) : d f x = deriv f x := by
  change TestFunction.lineDerivCLM ℝ 1 f x = deriv f x
  rw [TestFunction.lineDerivCLM_apply, ite_eq_left le_top,
    (f.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
  rfl

theorem hasDeriv (f : Line) (x : ℝ) : HasDerivAt f (d f x) x := by
  rw [d_apply]
  exact (f.contDiff.differentiable (by simp) x).hasDerivAt

theorem leibniz (f g : Line) : d (f*g) = d f * g + f * d g := by
  apply TestFunction.ext
  intro x
  rw [d_apply]
  exact ((hasDeriv f x).mul (hasDeriv g x)).deriv

theorem product (f : Line) : d (X f) = f + X (d f) := by
  apply TestFunction.ext
  intro x
  rw [d_apply]
  have h := ((hasDerivAt_id x).mul (hasDeriv f x)).deriv
  rw [one_mul] at h
  exact h

def apart (f g : Line) := Disjoint (tsupport f) (tsupport g)

theorem stable (f g : Line) (h : apart f g) : apart (X f) g ∧ apart f (X g) := by
  have he (u : Line) : tsupport (X u) ⊆ tsupport u :=
    tsupport_mul_subset_right (f := id) (g := (u : ℝ → ℝ))
  exact ⟨h.mono_left (he f), h.mono_right (he g)⟩

/-- A nonnegative plateau equal to one on an arbitrary compact set. -/
theorem plateau (K : Set ℝ) (hK : IsCompact K) :
    ∃ b : Line, (∀ x, 0 ≤ b x) ∧ ∀ x ∈ K, b x = 1 := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball 0
  let b : ContDiffBump (0 : ℝ) :=
    ⟨max r 1, max r 1 + 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      lt_add_one _⟩
  refine ⟨⟨b, b.contDiff, b.hasCompactSupport, subset_univ _⟩, b.nonneg', ?_⟩
  intro x hx
  exact b.one_of_mem_closedBall ((mem_ball.mp (hr hx)).le.trans (le_max_left _ _))

theorem cutoff (K : Set ℝ) (hK : IsCompact K) :
    ∃ k : Line, ∀ u : Line, (∀ x ∉ K, u x = 0) → u*k = u := by
  obtain ⟨k, _, hk⟩ := plateau K hK
  refine ⟨k, fun u hu ↦ TestFunction.ext fun x ↦ ?_⟩
  rw [product_apply]
  by_cases hx : x ∈ K
  · rw [hk x hx, mul_one]
  · rw [hu x hx, zero_mul]

theorem units : CurrentForm.LocalUnits Line := by
  intro f g
  obtain ⟨k,hk⟩ := cutoff _ (f.hasCompactSupport.isCompact.union g.hasCompactSupport.isCompact)
  exact ⟨k, hk f (fun _ hx ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hx (.inl h))),
    hk g (fun _ hx ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hx (.inr h)))⟩

theorem coordinates : CurrentForm.Coordinates X d where
  units := units
  product := product
  coord f g := TestFunction.ext fun x ↦
    (mul_assoc x (f x) (g x)).trans (mul_left_comm x (f x) (g x))

section Affine

/-- Translation of a scalar test by t. -/
def translate (t : ℝ) : Module.End ℝ Line where
  toFun f := ⟨fun x ↦ f (x-t), f.contDiff.comp (contDiff_id.sub contDiff_const),
    f.hasCompactSupport.comp_homeomorph (Homeomorph.subRight t), subset_univ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem translate_apply (t : ℝ) (f : Line) (x : ℝ) : translate t f x = f (x-t) := rfl

theorem translate_mul (t : ℝ) (f g : Line) :
    translate t (f*g) = translate t f * translate t g := rfl

theorem translate_chain (t : ℝ) (f : Line) : d (translate t f) = translate t (d f) := by
  apply TestFunction.ext
  intro x
  rw [d_apply, translate_apply, d_apply]
  exact deriv_comp_sub_const f t x

/-- The selected positive dilation scales tend to zero. -/
def scale (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem narrow : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- The unweighted dilation acts on the two arguments of a commutator. -/
def raw (n : ℕ) : Module.End ℝ Line where
  toFun f := ⟨fun x ↦ f ((scale n)⁻¹ * x), f.contDiff.comp (contDiff_const.mul contDiff_id),
    f.hasCompactSupport.comp_homeomorph
      (Homeomorph.mulLeft₀ _ (inv_pos.mpr (scale_pos n)).ne'), subset_univ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem raw_apply (n : ℕ) (f : Line) (x : ℝ) : raw n f x = f (x / scale n) := by
  rw [div_eq_inv_mul]
  rfl

theorem raw_mul (n : ℕ) (f g : Line) : raw n (f*g) = raw n f * raw n g := rfl

theorem raw_chain (n : ℕ) (f : Line) :
    d (raw n f) = (scale n)⁻¹ • raw n (d f) := by
  apply TestFunction.ext
  intro x
  rw [d_apply, smul_apply, raw_apply, d_apply, div_eq_inv_mul]
  exact deriv_comp_mul_left (scale n)⁻¹ f x

/-- The induced dilation on a bracket includes the inverse Jacobian. -/
def dilate (n : ℕ) : Module.End ℝ Line := (scale n)⁻¹ • raw n

theorem dilate_apply (n : ℕ) (f : Line) (x : ℝ) :
    dilate n f x = (scale n)⁻¹ * f (x / scale n) := by
  rw [div_eq_inv_mul]
  rfl

theorem translate_mass (t : ℝ) (f : Line) : (∫ x, translate t f x) = ∫ x, f x :=
  integral_sub_right_eq_self f t

theorem dilate_mass (n : ℕ) (f : Line) : (∫ x, dilate n f x) = ∫ x, f x := by
  simp only [dilate_apply]
  rw [integral_const_mul, Measure.integral_comp_div, abs_of_pos (scale_pos n), smul_eq_mul,
    inv_mul_cancel_left₀ (scale_pos n).ne']

end Affine

section Densities

def bumps : Set Line := {f | Density f}

theorem integrable (f : Line) : Integrable f :=
  f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport

theorem midpoint (f : Line) (hf : f ∈ bumps) (g : Line) (hg : g ∈ bumps) :
    (1/2 : ℝ) • (f + g) ∈ bumps := by
  change Density f at hf
  change Density g at hg
  refine ⟨integrable _, fun x ↦ ?_, ?_⟩
  · exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) (add_nonneg (hf.nonneg x) (hg.nonneg x))
  · change (∫ x, (1/2 : ℝ) * (f x + g x)) = 1
    rw [integral_const_mul, integral_add hf.integrable hg.integrable, hf.mass, hg.mass]
    norm_num

theorem moved (t : ℝ) (f : Line) (hf : f ∈ bumps) : translate t f ∈ bumps := by
  change Density f at hf
  exact ⟨integrable _, fun x ↦ hf.nonneg (x-t), (translate_mass t f).trans hf.mass⟩

theorem scaled (n : ℕ) (f : Line) (hf : f ∈ bumps) : dilate n f ∈ bumps := by
  change Density f at hf
  refine ⟨integrable _, fun x ↦ ?_, (dilate_mass n f).trans hf.mass⟩
  rw [dilate_apply]
  exact mul_nonneg (inv_nonneg.mpr (scale_pos n).le) (hf.nonneg _)

/-- Normalize a nonzero nonnegative test by its positive integral. -/
theorem nonnegSpan (f : Line) (hn : ∀ x, 0 ≤ f x) : f ∈ Submodule.span ℝ bumps := by
  by_cases hz : ∀ x, f x = 0
  · rw [show f = 0 from TestFunction.ext hz]
    exact Submodule.zero_mem _
  push Not at hz
  obtain ⟨x,hx⟩ := hz
  let m := ∫ t, f t
  have hm : 0 < m :=
    integral_pos_of_integrable_nonneg_nonzero f.continuous (integrable f) hn hx
  have h : m⁻¹ • f ∈ bumps := by
    refine ⟨integrable _, fun y ↦ mul_nonneg (inv_nonneg.mpr hm.le) (hn y), ?_⟩
    change (∫ y, m⁻¹ * f y) = 1
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hm.ne'
  have hv := (Submodule.span ℝ bumps).smul_mem m (Submodule.subset_span h)
  rwa [smul_inv_smul₀ hm.ne'] at hv

/-- Dominate a signed test on its support with a nonnegative plateau.
Subtracting the plateau again writes the test in the span of densities. -/
theorem generate (f : Line) : f ∈ Submodule.span ℝ bumps := by
  obtain ⟨k,hn,hk⟩ := plateau _ f.hasCompactSupport.isCompact
  obtain ⟨M,hM⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
  have hp := (norm_nonneg _).trans (hM 0)
  have ha : f + M • k ∈ Submodule.span ℝ bumps := by
    apply nonnegSpan
    intro x
    change 0 ≤ f x + M * k x
    by_cases h : x ∈ tsupport f
    · rw [hk x h, mul_one]
      have h' := hM x
      rw [Real.norm_eq_abs, abs_le] at h'
      exact neg_le_iff_add_nonneg.mp h'.1
    · rw [image_eq_zero_of_notMem_tsupport h, zero_add]
      exact mul_nonneg hp (hn x)
  have hb := (Submodule.span ℝ bumps).smul_mem M (nonnegSpan k hn)
  simpa only [add_sub_cancel_right] using (Submodule.span ℝ bumps).sub_mem ha hb

end Densities

/-- The concrete data for comparison by positive approximate identities. -/
def tests : Tests Line where
  B := bumps
  eval f := f
  translate := translate
  dilate := dilate
  scale := scale
  narrow := narrow
  density _ hf := hf
  mid := midpoint
  moved := moved
  generate := generate

/-- All pointwise and support hypotheses for exchanging the two
convolution integrals hold for these compactly supported smooth tests. -/
theorem smooth : CurrentConvolution.Smooth tests X d where
  pos := scale_pos
  add _ _ _ := rfl
  smul _ _ _ := rfl
  deriv := hasDeriv
  coord := X_apply
  shift := translate_apply
  scale := dilate_apply
  compact f := f.hasCompactSupport
  plateau := cutoff

section Reduction

/-- The spatial L² norm appearing in the first-derivative estimate. -/
def q (f : Line) : ℝ := Real.sqrt (∫ x, f x ^ 2)

theorem q_nonneg (f : Line) : 0 ≤ q f := Real.sqrt_nonneg _

theorem q_sq (f : Line) : q f ^ 2 = ∫ x, f x ^ 2 :=
  Real.sq_sqrt (integral_nonneg (fun _ ↦ sq_nonneg _))

theorem control : CurrentConvolution.L2Control tests q := by
  refine ⟨1, zero_le_one, fun u ↦ ?_⟩
  rw [one_mul, q_sq]
  exact le_rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {C : Line →ₗ[ℝ] Line →ₗ[ℝ] H}

/-- Only the commutator is assumed affine covariant. The induced action
on its distribution includes the Jacobian for dilations. -/
theorem affine {D : Line →ₗ[ℝ] H}
    (repr : ∀ f g, C f g = D (f * d g - d f * g))
    (T : ℝ → Module.End ℝ H) (S : ℕ → Module.End ℝ H)
    (shift : ∀ t f g, C (translate t f) (translate t g) = T t (C f g))
    (shrink : ∀ n f g, C (raw n f) (raw n g) = S n (C f g)) :
    (∀ t f, D (translate t f) = T t (D f)) ∧ (∀ n f, D (dilate n f) = S n (D f)) := by
  constructor
  · intro t f
    have chain (k) : d (translate t k) = (1:ℝ) • translate t (d k) := by
      rw [one_smul, translate_chain]
    simpa only [one_smul] using CurrentForm.affine coordinates repr (translate t) (T t)
      1 (translate_mul t) chain (shift t) f
  · intro n f
    exact CurrentForm.affine coordinates repr (raw n) (S n) (scale n)⁻¹
      (raw_mul n) (raw_chain n) (shrink n) f

/-- Concrete test-space reduction of the vacuum commutator. Its values
are translation fixed. The remaining test estimates are stated only for
ordinary compactly supported smooth functions and their L² norms. -/
theorem invariant {B : ℝ} (hB : 0 ≤ B)
    (est : ∀ f g, ‖C f g‖ ≤ B * (q f * q (d g) + q (d f) * q g))
    (mesh : CurrentForm.Meshes X d apart q) (approx : CurrentForm.PolynomialLimits q X d)
    (alt : ∀ f g, C f g = - C g f)
    (disjoint : ∀ f g, apart f g → C f g = 0)
    (T : ℝ → Module.End ℝ H) (S : ℕ → Module.End ℝ H)
    (atZero : ∀ u, T 0 u = u) (cont : ∀ u, Continuous fun x ↦ T x u)
    (iso : ∀ x y, ‖T x y‖ = ‖y‖) (isod : ∀ n y, ‖S n y‖ = ‖y‖)
    (shift : ∀ t f g, C (translate t f) (translate t g) = T t (C f g))
    (shrink : ∀ n f g, C (raw n f) (raw n g) = S n (C f g))
    (t : ℝ) (f g : Line) : T t (C f g) = C f g := by
  obtain ⟨D, ⟨repr, exch⟩, _⟩ := CurrentConvolution.decompose smooth coordinates
    stable q_nonneg control hB est mesh approx alt disjoint
  obtain ⟨ht,hd⟩ := affine repr T S shift shrink
  rw [repr]
  exact CurrentAverage.invariant tests D T atZero cont iso ht
    (fun n k ↦ (congrArg norm (hd n k)).trans (isod n _)) exch t _

end Reduction

end
end AreaAlgebra.CurrentTests
