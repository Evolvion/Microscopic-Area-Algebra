import AreaAlgebra.CurrentForm
import AreaAlgebra.CurrentAverage
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# Exchange of the convolution integrals in Lemma 48

On one compact set keep both the value and the derivative of a test.
The two integrated pairs agree by a scalar change of variables and
integration by parts. A scalar pairing of the distribution on this
fixed support extends to the Banach space of pairs by Hahn–Banach.
The smooth vector domain itself need not be complete.
-/

open Filter MeasureTheory Topology
namespace AreaAlgebra.CurrentConvolution
open CurrentAverage CurrentForm

variable {E H : Type*} [NonUnitalCommRing E] [Module ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X d : Module.End ℝ E} {C : E →ₗ[ℝ] E →ₗ[ℝ] H}
    {D : E →ₗ[ℝ] H} {b : Tests E}

/-- Pointwise test properties. The dilation includes the Jacobian of
a density. The cutoff is one on any given compact set. -/
structure Smooth (b : Tests E) (X d : Module.End ℝ E) : Prop where
  pos : ∀ n, 0 < b.scale n
  add : ∀ f g x, b.eval (f + g) x = b.eval f x + b.eval g x
  smul : ∀ (r : ℝ) f x, b.eval (r • f) x = r * b.eval f x
  deriv : ∀ f x, HasDerivAt (b.eval f) (b.eval (d f) x) x
  coord : ∀ f x, b.eval (X f) x = x * b.eval f x
  shift : ∀ t f x, b.eval (b.translate t f) x = b.eval f (x - t)
  scale : ∀ n f x, b.eval (b.dilate n f) x = (b.scale n)⁻¹ * b.eval f (x / b.scale n)
  compact : ∀ f, HasCompactSupport (b.eval f)
  plateau : ∀ K : Set ℝ, IsCompact K →
    ∃ k : E, ∀ u, (∀ x ∉ K, b.eval u x = 0) → u*k = u

theorem Smooth.cont (s : Smooth b X d) (f : E) : Continuous (b.eval f) :=
  continuous_iff_continuousAt.mpr fun x ↦ (s.deriv f x).continuousAt

theorem Smooth.derivShift (s : Smooth b X d) (t : ℝ) (f : E) (x : ℝ) :
    b.eval (d (b.translate t f)) x = b.eval (d f) (x - t) := by
  have he : b.eval (b.translate t f) = b.eval f ∘ (fun y ↦ y - t) := funext (s.shift t f)
  have h := s.deriv (b.translate t f) x
  rw [he] at h
  have hs : HasDerivAt (fun y : ℝ ↦ y - t) 1 x := (hasDerivAt_id x).sub_const t
  simpa only [mul_one] using h.unique ((s.deriv f (x - t)).comp x hs)

/-- First change scale in one integral, then reflect about t/2. -/
theorem scalar (f g : ℝ → ℝ) (t : ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ x, g x * f (t - a*x)) = ∫ y, f y * (a⁻¹ * g ((t-y)/a)) := by
  let z := fun y : ℝ ↦ f (t-y) * (a⁻¹ * g (y/a))
  calc
    _ = a * ∫ x, z (a*x) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [z]
      rw [mul_div_cancel_left₀ _ ha.ne']
      field_simp
    _ = ∫ y, z y := by
      rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr ha), smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    _ = _ := by
      rw [← integral_sub_left_eq_self z volume t]
      simp only [z, sub_sub_cancel]

/-- Moving a derivative between factors has no boundary term because
the first factor and its derivative have compact support. -/
theorem derivativeTransfer (s : Smooth b X d) (f h : E) (t : ℝ) :
    (∫ y, b.eval (d f) y * b.eval h (t-y)) =
      ∫ y, b.eval f y * b.eval (d h) (t-y) := by
  let v := fun y : ℝ ↦ b.eval h (t-y)
  let v' := fun y : ℝ ↦ - b.eval (d h) (t-y)
  have cv : Continuous v := (s.cont h).comp (continuous_const.sub continuous_id)
  have cv' : Continuous v' := ((s.cont (d h)).comp (continuous_const.sub continuous_id)).neg
  have hv (y : ℝ) : HasDerivAt v (v' y) y := by
    have hu : HasDerivAt (fun x : ℝ ↦ t-x) (-1) y := (hasDerivAt_id y).const_sub t
    simpa only [v, v', Function.comp_def, mul_neg, mul_one] using
      (s.deriv h (t-y)).comp y hu
  have ibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := b.eval f) (u' := b.eval (d f)) (v := v) (v' := v')
    (fun x _ ↦ s.deriv f x) (fun x _ ↦ hv x)
    (((s.cont f).mul cv').integrable_of_hasCompactSupport (s.compact f).mul_right)
    (((s.cont (d f)).mul cv).integrable_of_hasCompactSupport (s.compact (d f)).mul_right)
    (((s.cont f).mul cv).integrable_of_hasCompactSupport (s.compact f).mul_right)
  simpa only [v, v', mul_neg, integral_neg, neg_inj] using ibp.symm

/-- The ambient Banach space on a common compact set. -/
abbrev Jets (K : Set ℝ) := C(↥K, ℝ) × C(↥K, ℝ)

noncomputable def Smooth.restrict (s : Smooth b X d) (K : Set ℝ) :
    E →ₗ[ℝ] C(↥K, ℝ) where
  toFun f := ⟨fun x ↦ b.eval f x, (s.cont f).comp continuous_subtype_val⟩
  map_add' f g := by ext x; exact s.add f g x
  map_smul' r f := by ext x; exact s.smul r f x

noncomputable def Smooth.jet (s : Smooth b X d) (K : Set ℝ) :
    E →ₗ[ℝ] Jets K := (s.restrict K).prod ((s.restrict K).comp d)

theorem Smooth.translated (s : Smooth b X d) (K : Set ℝ) (f : E) :
    Continuous fun x ↦ s.jet K (b.translate x f) := by
  apply Continuous.prodMk
  · apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous fun p : ℝ × K ↦ b.eval (b.translate p.1 f) p.2
    simp only [s.shift]
    exact (s.cont f).comp ((continuous_subtype_val.comp continuous_snd).sub continuous_fst)
  · apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous fun p : ℝ × K ↦ b.eval (d (b.translate p.1 f)) p.2
    simp only [s.derivShift]
    exact (s.cont (d f)).comp ((continuous_subtype_val.comp continuous_snd).sub continuous_fst)

variable {K : Set ℝ}

section Integrals
variable [CompactSpace ↥K]

/-- Translates weighted by a compact test are Bochner integrable as
pairs of continuous functions, even if the original domain is incomplete. -/
theorem Smooth.integrable (s : Smooth b X d) (K : Set ℝ) [CompactSpace ↥K]
    (f g : E) {r : ℝ → ℝ} (hr : Continuous r) :
    Integrable fun x ↦ b.eval g x • s.jet K (b.translate (r x) f) := by
  have hc := (s.cont g).smul ((s.translated K f).comp hr)
  exact hc.integrable_of_hasCompactSupport
    ((s.compact g).smul_right (f' := fun x ↦ s.jet K (b.translate (r x) f)))

/-- The two convolution integrals agree as value-and-derivative pairs
on any compact set. This comparison involves only the test functions. -/
theorem jetsEqual (s : Smooth b X d) (K : Set ℝ) [CompactSpace ↥K] (f g : E) (n : ℕ) :
    (∫ x, b.eval g x • s.jet K (b.translate (b.scale n * x) f)) =
      ∫ x, b.eval f x • s.jet K (b.translate x (b.dilate n g)) := by
  have hl := s.integrable K f g (r := fun x ↦ b.scale n * x) (continuous_const.mul continuous_id)
  have hr := s.integrable K (b.dilate n g) f (r := fun x ↦ x) continuous_id
  apply Prod.ext
  · ext t
    let L : Jets K →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ t).comp
      (ContinuousLinearMap.fst ℝ C(↥K, ℝ) C(↥K, ℝ))
    change L _ = L _
    rw [← L.integral_comp_comm hl, ← L.integral_comp_comm hr]
    change (∫ x, b.eval g x * b.eval (b.translate (b.scale n * x) f) t) =
      ∫ x, b.eval f x * b.eval (b.translate x (b.dilate n g)) t
    simp only [s.shift, s.scale]
    exact scalar _ _ _ (s.pos n)
  · ext t
    let L : Jets K →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ t).comp
      (ContinuousLinearMap.snd ℝ C(↥K, ℝ) C(↥K, ℝ))
    change L _ = L _
    rw [← L.integral_comp_comm hl, ← L.integral_comp_comm hr]
    change (∫ x, b.eval g x * b.eval (d (b.translate (b.scale n * x) f)) t) =
      ∫ x, b.eval f x * b.eval (d (b.translate x (b.dilate n g))) t
    simp only [s.derivShift]
    rw [← derivativeTransfer s f (b.dilate n g)]
    simp only [s.scale]
    exact scalar _ _ _ (s.pos n)

end Integrals

def Supported (b : Tests E) (K : Set ℝ) (u : E) : Prop :=
  ∀ x ∉ K, b.eval u x = 0

def Smooth.space (s : Smooth b X d) (K : Set ℝ) : Submodule ℝ E where
  carrier := {u | Supported b K u}
  zero_mem' := by
    intro x _
    simpa using s.smul 0 (0 : E) x
  add_mem' := by
    intro f g hf hg x hx
    rw [s.add, hf x hx, hg x hx, add_zero]
  smul_mem' := by
    intro a f hf x hx
    rw [s.smul, hf x hx, mul_zero]

/-- Every translate that has nonzero coefficient in either integral is
supported on the same compact sum of two supports. -/
theorem commonSupport (s : Smooth b X d) (f g : E) (n : ℕ) :
    ∃ K : Set ℝ, IsCompact K ∧
      (∀ x, b.eval g x ≠ 0 → Supported b K (b.translate (b.scale n * x) f)) ∧
      (∀ x, b.eval f x ≠ 0 → Supported b K (b.translate x (b.dilate n g))) := by
  let A : ℝ × ℝ → ℝ := fun p ↦ b.scale n * p.1 + p.2
  have hc : Continuous A := (continuous_const.mul continuous_fst).add continuous_snd
  refine ⟨_, ((s.compact g).isCompact.prod (s.compact f).isCompact).image hc, ?_, ?_⟩
  · intro x hx t ht
    rw [s.shift]
    by_contra hv
    apply ht
    refine ⟨(x, t - b.scale n*x), ⟨subset_tsupport _ hx, subset_tsupport _ hv⟩, ?_⟩
    dsimp only [A]
    ring
  · intro x hx t ht
    rw [s.shift, s.scale]
    by_cases hz : b.eval g ((t-x)/b.scale n) = 0
    · rw [hz, mul_zero]
    exfalso
    apply ht
    refine ⟨((t-x)/b.scale n, x), ⟨subset_tsupport _ hz, subset_tsupport _ hx⟩, ?_⟩
    dsimp only [A]
    rw [mul_div_cancel₀ _ (s.pos n).ne', sub_add_cancel]

/-- A fixed-support bound, expressed in the uniform first-derivative norm. -/
def LocalBound (s : Smooth b X d) (D : E →ₗ[ℝ] H) (K : Set ℝ) [CompactSpace ↥K] : Prop :=
  ∃ A : ℝ, ∀ u, Supported b K u → ‖D u‖ ≤ A * ‖s.jet K u‖

/-- Only one real functional is extended, so no Hilbert completion of
the smooth domain or vector-valued Hahn–Banach assumption is needed. -/
theorem extension (s : Smooth b X d) [CompactSpace ↥K] (bound : LocalBound s D K) (z : H) :
    ∃ L : Jets K →L[ℝ] ℝ, ∀ u, Supported b K u → L (s.jet K u) = inner ℝ z (D u) := by
  obtain ⟨A,hA⟩ := bound
  let S := s.space K
  let J := (s.jet K).comp S.subtype
  let F := (innerₗ H z).comp (D.comp S.subtype)
  have bd : ∃ M : ℝ, ∀ u, ‖F u‖ ≤ M * ‖J u‖ := by
    refine ⟨‖z‖ * A, fun u ↦ ?_⟩
    rw [mul_assoc]
    exact (norm_inner_le_norm z (D u.val)).trans
      (mul_le_mul_of_nonneg_left (hA u.val u.property) (norm_nonneg _))
  obtain ⟨L,hL,_⟩ := exists_extension_norm_eq J.range (F.compLeftInverse J)
  refine ⟨L, fun u hu ↦ ?_⟩
  let v : S := ⟨u,hu⟩
  exact (hL (J.rangeRestrict v)).trans (F.compLeftInverse_apply_of_bdd J bd v _ rfl)

/-- Exchange follows from the fixed-support estimate. The two orders
of integration are compared before any functional is applied. -/
theorem exchangeOfBound (s : Smooth b X d)
    (bound : ∀ (K : Set ℝ) [CompactSpace ↥K], LocalBound s D K) : Exchange b D := by
  intro f _ g _ n
  obtain ⟨K,hK,hl,hr⟩ := commonSupport s f g n
  let _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  obtain ⟨L,hL⟩ := extension s (bound K) (D f)
  have h := congrArg L (jetsEqual s K f g n)
  rw [← L.integral_comp_comm (s.integrable K f g (r := fun x ↦ b.scale n * x)
        (continuous_const.mul continuous_id)),
      ← L.integral_comp_comm (s.integrable K (b.dilate n g) f (r := fun x ↦ x) continuous_id)] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [map_smul, smul_eq_mul]
    by_cases hx : b.eval g x = 0
    · rw [hx, zero_mul, zero_mul]
    rw [hL _ (hl x hx)]
  · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [map_smul, smul_eq_mul]
    by_cases hx : b.eval f x = 0
    · rw [hx, zero_mul, zero_mul]
    rw [hL _ (hr x hx)]

variable {q : E → ℝ}

/-- The test seminorm in the energy estimate is bounded by the line
L² norm up to a common normalization, as supplied by Plancherel. -/
def L2Control (b : Tests E) (q : E → ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ u, q u ^ 2 ≤ A * ∫ x, b.eval u x ^ 2

/-- On a compact set an L² bound costs at most the square root of
the measure times a uniform bound. -/
theorem supControl (hq : ∀ u, 0 ≤ q u) (l2 : L2Control b q) (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u, Supported b K u → ∀ r : ℝ, 0 ≤ r →
      (∀ x ∈ K, ‖b.eval u x‖ ≤ r) → q u ≤ B*r := by
  obtain ⟨A,hA,h⟩ := l2
  refine ⟨Real.sqrt (A * volume.real K), Real.sqrt_nonneg _, ?_⟩
  intro u hu r hr he
  have int : (∫ x, b.eval u x ^ 2) ≤ volume.real K * r^2 := by
    have out : ∀ x ∉ K, b.eval u x ^ 2 = 0 := by
      intro x hx
      rw [hu x hx, sq, zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero out, ← smul_eq_mul,
      ← setIntegral_const]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦ sq_nonneg (b.eval u x))
      (integrableOn_const (μ := volume) (C := r^2) hK.measure_lt_top.ne) ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    simpa only [Real.norm_eq_abs, sq_abs] using
      (sq_le_sq₀ (norm_nonneg _) hr).mpr (he x hx)
  apply (sq_le_sq₀ (hq _) (mul_nonneg (Real.sqrt_nonneg _) hr)).mp
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hA measureReal_nonneg), mul_assoc]
  exact (h u).trans (mul_le_mul_of_nonneg_left int hA)

theorem supportedDerivative (s : Smooth b X d) (hK : IsCompact K) {u : E}
    (hu : Supported b K u) : Supported b K (d u) := by
  have sub : tsupport (b.eval u) ⊆ K := by
    refine closure_minimal ?_ hK.isClosed
    intro x hx
    exact by_contra fun hn ↦ hx (hu x hn)
  intro x hx
  exact (s.deriv u x).unique (HasDerivAt.of_notMem_tsupport (fun h ↦ hx (sub h)))

/-- Both the test and its coordinate multiple, each with one
derivative, are controlled by the norm of the single pair. -/
theorem jetControl (s : Smooth b X d) (rules : Coordinates X d)
    (hq : ∀ u, 0 ≤ q u) (l2 : L2Control b q) (K : Set ℝ) [CompactSpace ↥K] :
    ∃ M : ℝ, ∀ u, Supported b K u →
      q u ≤ M * ‖s.jet K u‖ ∧ q (d u) ≤ M * ‖s.jet K u‖ ∧
      q (X u) ≤ M * ‖s.jet K u‖ ∧ q (d (X u)) ≤ M * ‖s.jet K u‖ := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨B,hB,ctrl⟩ := supControl hq l2 hK
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (f := id) continuousOn_id
  refine ⟨B * (1 + |R|), fun u hu ↦ ?_⟩
  let r := ‖s.jet K u‖
  have hr : 0 ≤ r := norm_nonneg _
  have hx : Supported b K (X u) := by
    intro x ht
    rw [s.coord, hu x ht, mul_zero]
  have val (x : ℝ) (ht : x ∈ K) : ‖b.eval u x‖ ≤ r :=
    ((s.jet K u).1.norm_coe_le_norm ⟨x,ht⟩).trans (norm_fst_le _)
  have der (x : ℝ) (ht : x ∈ K) : ‖b.eval (d u) x‖ ≤ r :=
    ((s.jet K u).2.norm_coe_le_norm ⟨x,ht⟩).trans (norm_snd_le _)
  have aux (v : E) (hv : Supported b K v) (pt : ∀ x ∈ K, ‖b.eval v x‖ ≤ r + |R| * r) :
      q v ≤ B * (1 + |R|) * r := by
    rw [mul_assoc, add_mul, one_mul]
    exact ctrl v hv _ (by positivity) pt
  refine ⟨aux u hu ?_, aux _ (supportedDerivative s hK hu) ?_, aux _ hx ?_,
    aux _ (supportedDerivative s hK hx) ?_⟩
  · intro x ht
    exact (val x ht).trans (le_add_of_nonneg_right (by positivity))
  · intro x ht
    exact (der x ht).trans (le_add_of_nonneg_right (by positivity))
  · intro x ht
    rw [s.coord, norm_mul]
    exact (mul_le_mul ((hR x ht).trans (le_abs_self _)) (val x ht)
      (norm_nonneg _) (abs_nonneg _)).trans (le_add_of_nonneg_left hr)
  · intro x ht
    rw [rules.product, s.add, s.coord]
    refine (norm_add_le _ _).trans (add_le_add (val x ht) ?_)
    rw [norm_mul]
    exact mul_le_mul ((hR x ht).trans (le_abs_self _)) (der x ht)
      (norm_nonneg _) (abs_nonneg _)

/-- A common cutoff reduces D on each compact set to the first
coordinate difference of C. Its two terms give the required bound. -/
theorem localBound (s : Smooth b X d) (rules : Coordinates X d)
    (hq : ∀ u, 0 ≤ q u) (l2 : L2Control b q) {B : ℝ} (hB : 0 ≤ B)
    (est : ∀ f g, ‖C f g‖ ≤ B * (q f * q (d g) + q (d f) * q g))
    (repr : ∀ f g, C f g = D (f * d g - d f * g))
    (K : Set ℝ) [CompactSpace ↥K] : LocalBound s D K := by
  obtain ⟨k,hk⟩ := s.plateau K (isCompact_iff_compactSpace.mpr inferInstance)
  obtain ⟨M,hM⟩ := jetControl s rules hq l2 K
  let L : E → ℝ := fun v ↦ B * (M * q (d v) + M * q v)
  refine ⟨‖(2 : ℝ)⁻¹‖ * (L (X k) + L k), fun u hu ↦ ?_⟩
  let r := ‖s.jet K u‖
  have cmp (w v : E) (hw : q w ≤ M*r) (hdw : q (d w) ≤ M*r) :
      ‖C w v‖ ≤ L v * r := by
    refine (est w v).trans ((mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right hw (hq _))
      (mul_le_mul_of_nonneg_right hdw (hq _))) hB).trans ?_)
    dsimp only [L]
    exact le_of_eq (by ring)
  obtain ⟨hu₀,hu₁,hx₀,hx₁⟩ := hM u hu
  rw [atCutoff rules repr (hk u hu), first_apply, norm_smul, mul_assoc, add_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (cmp _ _ hu₀ hu₁) (cmp _ _ hx₀ hx₁))) (norm_nonneg _)

/-- Exchange for the distribution obtained by CurrentForm.decompose.
The only analytic bound is on the original commutator. -/
theorem exchange (s : Smooth b X d) (rules : Coordinates X d)
    (hq : ∀ u, 0 ≤ q u) (l2 : L2Control b q) {B : ℝ} (hB : 0 ≤ B)
    (est : ∀ f g, ‖C f g‖ ≤ B * (q f * q (d g) + q (d f) * q g))
    (repr : ∀ f g, C f g = D (f * d g - d f * g)) : Exchange b D :=
  exchangeOfBound s (localBound s rules hq l2 hB est repr)

/-- From test-function bounds and locality to a unique distribution
satisfying the scalar convolution identity. In particular there is no
hypothesis about integrating an unbounded field on the invariant domain. -/
theorem decompose (s : Smooth b X d) (rules : Coordinates X d)
    {apart : E → E → Prop} (stable : ∀ f g, apart f g → apart (X f) g ∧ apart f (X g))
    (hq : ∀ u, 0 ≤ q u) (l2 : L2Control b q) {B : ℝ} (hB : 0 ≤ B)
    (est : ∀ f g, ‖C f g‖ ≤ B * (q f * q (d g) + q (d f) * q g))
    (mesh : Meshes X d apart q) (approx : PolynomialLimits q X d)
    (alt : ∀ f g, C f g = - C g f)
    (disjoint : ∀ f g, apart f g → C f g = 0) :
    ∃! D : E →ₗ[ℝ] H, (∀ f g, C f g = D (f * d g - d f * g)) ∧ Exchange b D := by
  have data := ofBounds rules stable hq hB est mesh approx
  obtain ⟨D,repr,unique⟩ := CurrentForm.decompose data alt disjoint
  exact ⟨D, ⟨repr, exchange s rules hq l2 hB est repr⟩, fun F h ↦ unique F h.1⟩

end AreaAlgebra.CurrentConvolution
