import AreaAlgebra.CurrentFlow
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Regularity of the affine tests in the stress comparison

A compactly supported C² perturbation of the identity controls the
inverse transport and the logarithmic shift. Plancherel bounds the
free vector through the first derivative of the test difference.
The estimates precede application of the unitaries, so no regularity
of an unbounded field on vectors outside its domain is required.
-/

open MeasureTheory Filter Topology Set
open scoped FourierTransform SchwartzMap ContDiff LineDeriv
namespace AreaAlgebra.CurrentRegular
open CurrentFlow CurrentTransfer

/-- Scalar flow assumptions at a sequence of times. The constants
bound the forward displacement and its first two derivatives on
the fixed interval. The inverse estimates will follow. -/
structure Flow (c : ℕ → ℂ) where
  I : Set ℝ
  compact : IsCompact I
  convex : Convex ℝ I
  U : ℕ → ℝ ≃ₜ ℝ
  smooth : ∀ n, ContDiff ℝ (1+1) (U n)
  outside : ∀ n x, x ∉ I → U n x = x
  δ : ℕ → ℝ
  positive : ∀ n, 0 < δ n
  small : Tendsto δ atTop (𝓝 0)
  scale : ∀ n, ‖c n‖ * δ n ≤ 1
  m : ℝ
  M : ℝ
  lower : 0 < m
  upper : 0 ≤ M
  oriented : ∀ n x, m ≤ deriv (U n) x
  speed : ∀ n x, x ∈ I → ‖U n x - x‖ ≤ M * δ n ∧
    ‖deriv (U n) x - 1‖ ≤ M * δ n ∧ ‖deriv (deriv (U n)) x‖ ≤ M * δ n

variable {c : ℕ → ℂ}

namespace Flow
variable (p : Flow c)

noncomputable def V (n : ℕ) : ℝ → ℝ := (p.U n).symm

noncomputable def h (n : ℕ) : ℝ → ℝ := deriv (fun x ↦ Real.log (deriv (p.U n) x))

theorem inside (n : ℕ) {x : ℝ} (hx : x ∈ p.I) : p.V n x ∈ p.I := by
  by_contra hn
  have he := p.outside n _ hn
  have e : p.U n (p.V n x) = x := (p.U n).apply_symm_apply x
  rw [e] at he
  exact hn (he ▸ hx)

theorem derivPos (n : ℕ) (x : ℝ) : 0 < deriv (p.U n) x :=
  p.lower.trans_le (p.oriented n x)

/-- Differentiate the inverse through the original diffeomorphism. -/
theorem inverse (n : ℕ) (x : ℝ) :
    HasDerivAt (p.V n) (deriv (p.U n) (p.V n x))⁻¹ x := by
  have hu := ((p.smooth n).differentiable (by norm_num) (p.V n x)).hasDerivAt
  exact HasDerivAt.of_local_left_inverse (p.U n).symm.continuous.continuousAt hu
    (p.derivPos _ _).ne' (Eventually.of_forall (p.U n).apply_symm_apply)

/-- The logarithmic anomaly is evaluated on the original flow. -/
theorem logSlope (n : ℕ) (x : ℝ) :
    p.h n x = deriv (deriv (p.U n)) x / deriv (p.U n) x := by
  have hu := ((p.smooth n).deriv'.differentiable one_ne_zero x).hasDerivAt
  exact (hu.log (p.derivPos n x).ne').deriv

theorem continuousLogSlope (n : ℕ) : Continuous (p.h n) := by
  simp_rw [funext (p.logSlope n)]
  exact ((p.smooth n).deriv'.continuous_deriv le_rfl).div
    ((p.smooth n).continuous_deriv (by norm_num)) (fun x ↦ (p.derivPos n x).ne')

/-- All changes vanish off the fixed interval, including the two
derivative terms. -/
theorem stationary (n : ℕ) {x : ℝ} (hx : x ∉ p.I) :
    p.V n x = x ∧ deriv (p.V n) x = 1 ∧ p.h n x = 0 := by
  have fixed : p.V n x = x := by
    apply (p.U n).injective
    rw [V, Homeomorph.apply_symm_apply, p.outside n _ hx]
  have near : ⇑(p.U n) =ᶠ[𝓝 x] id := by
    filter_upwards [p.compact.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact p.outside n _ hy
  have one : deriv (p.U n) x = 1 := near.deriv_eq.trans (hasDerivAt_id x).deriv
  have zero : deriv (deriv (p.U n)) x = 0 := by
    rw [near.deriv.deriv_eq]
    simp
  rw [(p.inverse n x).deriv, fixed, one, p.logSlope, zero, zero_div, inv_one]
  exact ⟨rfl,rfl,rfl⟩

theorem quotient (n : ℕ) (x : ℝ) {y : ℝ} (hy : ‖y‖ ≤ p.M * p.δ n) :
    ‖y / deriv (p.U n) x‖ ≤ (p.M / p.m) * p.δ n := by
  rw [norm_div, Real.norm_eq_abs (deriv (p.U n) x), abs_of_pos (p.derivPos _ _),
    div_mul_eq_mul_div]
  exact div_le_div₀ (mul_nonneg p.upper (p.positive n).le) hy p.lower (p.oriented n x)

/-- The same first-order scale controls the inverse displacement,
its derivative error, and the original logarithmic anomaly. -/
theorem errors (n : ℕ) {x : ℝ} (hx : x ∈ p.I) :
    ‖p.V n x - x‖ ≤ p.M * p.δ n ∧
    ‖deriv (p.V n) x - 1‖ ≤ (p.M / p.m) * p.δ n ∧
    ‖p.h n x‖ ≤ (p.M / p.m) * p.δ n := by
  obtain ⟨h₀,h₁,_⟩ := p.speed n _ (p.inside n hx)
  have he : p.U n (p.V n x) = x := (p.U n).apply_symm_apply x
  rw [he, norm_sub_rev] at h₀
  refine ⟨h₀,?_,?_⟩
  · rw [(p.inverse n x).deriv]
    have eq (z : ℝ) (hz : 0 < z) : z⁻¹ - 1 = (1-z)/z := by field_simp
    rw [eq _ (p.derivPos _ _)]
    exact p.quotient n _ (by rw [norm_sub_rev]; exact h₁)
  · rw [p.logSlope]
    exact p.quotient n x (p.speed n _ hx).2.2

/-- The uniform constants for the test and its derivatives come from
compactness. They may depend on the probe but are independent of n. -/
theorem testBounds (g : 𝓢(ℝ, ℂ)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ p.I,
      ‖g x‖ ≤ L ∧ ‖deriv g x‖ ≤ L ∧ ‖deriv (deriv g) x‖ ≤ L := by
  have sm : ContDiff ℝ (1+1) g := g.smooth 2
  obtain ⟨a,ha⟩ := p.compact.exists_bound_of_continuousOn sm.continuous.continuousOn
  obtain ⟨b,hb⟩ := p.compact.exists_bound_of_continuousOn
    (sm.continuous_deriv (by norm_num)).continuousOn
  obtain ⟨d,hd⟩ := p.compact.exists_bound_of_continuousOn
    (sm.deriv'.continuous_deriv le_rfl).continuousOn
  refine ⟨max 0 (max a (max b d)),le_max_left _ _,fun x hx ↦ ?_⟩
  exact ⟨(ha x hx).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hb x hx).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)),
    (hd x hx).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))⟩

/-- Composition by the inverse changes the test by O(δ) in C¹.
The chain rule separates the change of argument from the Jacobian. -/
theorem pullback (g : 𝓢(ℝ, ℂ)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n x, x ∈ p.I →
      ‖g (p.V n x) - g x‖ ≤ A * p.δ n ∧
      ‖deriv (g ∘ p.V n) x - deriv g x‖ ≤ A * p.δ n := by
  obtain ⟨L,hL,hg⟩ := p.testBounds g
  have hm := div_nonneg p.upper p.lower.le
  have hu := p.upper
  refine ⟨p.M / p.m * L + L*p.M,by positivity,?_⟩
  intro n x hx
  obtain ⟨he,hj,_⟩ := p.errors n hx
  have hx' := p.inside n hx
  have hd := p.positive n
  have val := p.convex.norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ g.differentiable y) (fun y hy ↦ (hg y hy).2.1) hx hx'
  have sm : ContDiff ℝ (1+1) g := g.smooth 2
  have der := p.convex.norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ sm.deriv'.differentiable one_ne_zero y) (fun y hy ↦ (hg y hy).2.2) hx hx'
  have gap : L * ‖p.V n x - x‖ ≤ L*p.M*p.δ n := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left he hL
  rw [add_mul]
  refine ⟨(val.trans gap).trans (le_add_of_nonneg_left (by positivity)), ?_⟩
  have chain := (g.differentiable _).hasDerivAt.scomp x (p.inverse n x)
  rw [chain.deriv, ← (p.inverse n x).deriv]
  have sub (a : ℝ) (u v : ℂ) : a • u - v = (a - 1) • u + (u - v) := by
    rw [sub_smul, one_smul, sub_add_sub_cancel]
  rw [sub]
  refine (norm_add_le _ _).trans (add_le_add ?_ (der.trans gap))
  rw [norm_smul]
  exact (mul_le_mul hj (hg _ hx').2.1 (norm_nonneg _) (by positivity)).trans_eq (by ring)

noncomputable def anomaly (γ : ℂ) (g : 𝓢(ℝ, ℂ)) (n : ℕ) : ℂ :=
  γ * ∫ x, g x * (p.h n x : ℂ)

theorem integrable (g : 𝓢(ℝ, ℂ)) (n : ℕ) :
    Integrable fun x ↦ g x * (p.h n x : ℂ) := by
  have hc := g.continuous.mul (Complex.continuous_ofReal.comp (p.continuousLogSlope n))
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro p.compact
  intro x hx
  change g x * (p.h n x : ℂ) = 0
  rw [(p.stationary n hx).2.2, Complex.ofReal_zero, mul_zero]

/-- Compact support of the logarithmic shift gives a uniform
first-order bound on its pairing with every fixed test. -/
theorem anomalyBound (γ : ℂ) (g : 𝓢(ℝ, ℂ)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n, ‖p.anomaly γ g n‖ ≤ A * p.δ n := by
  obtain ⟨L,hL,hg⟩ := p.testBounds g
  have hm := div_nonneg p.upper p.lower.le
  have hv : 0 ≤ volume.real p.I := measureReal_nonneg
  refine ⟨‖γ‖ * (L * (p.M / p.m)) * volume.real p.I,by positivity,fun n ↦ ?_⟩
  have hs : ∀ x ∉ p.I, g x * (p.h n x : ℂ) = 0 := by
    intro x hx
    rw [(p.stationary n hx).2.2, Complex.ofReal_zero, mul_zero]
  have hb (x : ℝ) (hx : x ∈ p.I) :
      ‖g x * (p.h n x : ℂ)‖ ≤ L * (p.M / p.m * p.δ n) := by
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (hg x hx).1 (p.errors n hx).2.2 (norm_nonneg _) hL
  rw [anomaly, norm_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  refine (mul_le_mul_of_nonneg_left
    (norm_setIntegral_le_of_norm_le_const p.compact.measure_lt_top hb)
    (norm_nonneg γ)).trans_eq ?_
  ring

end Flow

/-- With the positive sign in the paper's Fourier transform,
positive momenta correspond to negative Mathlib frequencies.
A fixed Fourier normalization is left to the free current. -/
noncomputable def positiveMoment (g : 𝓢(ℝ, ℂ)) : ℝ :=
  ∫ ξ in Iio (0:ℝ), |2 * Real.pi * ξ| * ‖𝓕 g ξ‖^2

/-- The first moment defining the one-current norm is bounded by the
ordinary H¹ norm. The derivative retains both frequency signs. -/
theorem firstMoment (g : 𝓢(ℝ, ℂ)) :
    positiveMoment g ≤ (∫ x, ‖g x‖^2) + ∫ x, ‖deriv g x‖^2 := by
  let w := ∂_{(1:ℝ)} g
  have dw (x : ℝ) : w x = deriv g x := by
    rw [show w = ∂_{(1:ℝ)} g from rfl, SchwartzMap.lineDerivOp_apply_eq_fderiv,
      fderiv_apply_one_eq_deriv]
  have hw (ξ : ℝ) : ‖𝓕 w ξ‖ = |2*Real.pi*ξ| * ‖𝓕 g ξ‖ := by
    have ht : (inner ℝ · (1:ℝ)).HasTemperateGrowth :=
      ((innerSL ℝ).flip (1:ℝ)).hasTemperateGrowth
    unfold w
    rw [SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply ht, Real.inner_apply, mul_one, norm_smul,
      norm_smul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    norm_num [abs_mul, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_assoc]
  have sqInt (f : 𝓢(ℝ, ℂ)) : Integrable fun ξ ↦ ‖f ξ‖^2 :=
    (f.memLp _ volume).integrable_norm_pow (p := 2) (by decide)
  have both := (sqInt (𝓕 g)).add (sqInt (𝓕 w))
  calc
    _ ≤ ∫ ξ in Iio (0:ℝ), ‖𝓕 g ξ‖^2 + ‖𝓕 w ξ‖^2 := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦
        mul_nonneg (abs_nonneg _) (sq_nonneg _)) both.integrableOn ?_
      filter_upwards with ξ
      change |2*Real.pi*ξ| * ‖𝓕 g ξ‖^2 ≤ ‖𝓕 g ξ‖^2 + ‖𝓕 w ξ‖^2
      rw [hw, mul_pow]
      have h : |2*Real.pi*ξ| ≤ 1 + |2*Real.pi*ξ|^2 := by
        nlinarith [sq_nonneg (|2*Real.pi*ξ| - 1/2)]
      simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right h (sq_nonneg ‖𝓕 g ξ‖)
    _ ≤ ∫ ξ, ‖𝓕 g ξ‖^2 + ‖𝓕 w ξ‖^2 :=
      setIntegral_le_integral both (Eventually.of_forall fun x ↦ add_nonneg
        (sq_nonneg _) (sq_nonneg _))
    _ = _ := by
      rw [integral_add (sqInt _) (sqInt _), SchwartzMap.integral_norm_sq_fourier,
        SchwartzMap.integral_norm_sq_fourier]
      simp only [dw]

/-- Fixed support converts uniform test errors into squared L²
errors with a single volume factor. -/
theorem mass {I : Set ℝ} (compact : IsCompact I) {g : ℝ → ℂ}
    (outside : ∀ x ∉ I, g x = 0) {A : ℝ} (bound : ∀ x ∈ I, ‖g x‖ ≤ A) :
    (∫ x, ‖g x‖^2) ≤ A^2 * volume.real I := by
  have hs : ∀ x ∉ I, ‖g x‖^2 = 0 := by
    intro x hx
    rw [outside _ hx, norm_zero, sq, zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const compact.measure_lt_top
  intro x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (bound x hx))).mpr (bound x hx)

theorem Flow.momentBound (p : Flow c) (g : 𝓢(ℝ, ℂ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n (w : 𝓢(ℝ, ℂ)), (∀ x, w x = g (p.V n x)) →
      positiveMoment (w - g) ≤ B * (p.δ n)^2 := by
  obtain ⟨A,hA,hp⟩ := p.pullback g
  have hv : 0 ≤ volume.real p.I := measureReal_nonneg
  refine ⟨2 * A^2 * volume.real p.I,by positivity,?_⟩
  intro n w hw
  have out (x : ℝ) (hx : x ∉ p.I) : (w-g) x = 0 := by
    rw [sub_apply, hw, (p.stationary n hx).1, sub_self]
  have dout (x : ℝ) (hx : x ∉ p.I) : deriv (w-g) x = 0 := by
    have he : ⇑(w-g) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [p.compact.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact out y hy
    rw [he.deriv_eq]
    simp
  have v (x : ℝ) (hx : x ∈ p.I) : ‖(w-g) x‖ ≤ A * p.δ n := by
    rw [sub_apply, hw]
    exact (hp n x hx).1
  have dv (x : ℝ) (hx : x ∈ p.I) : ‖deriv (w-g) x‖ ≤ A * p.δ n := by
    have e : ⇑w = g ∘ p.V n := funext hw
    change ‖deriv (⇑w - ⇑g) x‖ ≤ _
    rw [deriv_sub (w.differentiable x) (g.differentiable x), e]
    exact (hp n x hx).2
  exact (firstMoment _).trans ((add_le_add (mass p.compact out v)
    (mass p.compact dout dv)).trans_eq (by ring))

variable {F G K B : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]
  {l : Transport F G} {r : Orbit G K B}

/-- A jointly smooth time family with fixed compact support supplies
the scalar assumptions in Flow. No explicit rate of convergence of
any derivative is needed for this constructor. -/
structure SmoothPath (c : ℕ → ℂ) where
  I : Set ℝ
  compact : IsCompact I
  convex : Convex ℝ I
  U : ℝ → ℝ ≃ₜ ℝ
  smooth : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ U z.1 z.2)
  initial : ∀ x, U 0 x = x
  outside : ∀ t x, x ∉ I → U t x = x
  oriented : ∀ t x, 0 < deriv (U t) x
  δ : ℕ → ℝ
  positive : ∀ n, 0 < δ n
  small : Tendsto δ atTop (𝓝 0)
  scale : ∀ n, ‖c n‖ * δ n ≤ 1

namespace SmoothPath

/-- Continuity of the mixed derivatives follows by differentiating
along the spatial coordinate of the time-space plane. -/
theorem spatial {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ f z.1 z.2)) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ deriv (f z.1) z.2) := by
  let F : ℝ × ℝ → ℝ := fun z ↦ f z.1 z.2
  have eq : (fun z : ℝ × ℝ ↦ deriv (f z.1) z.2) =
      (fun z ↦ fderiv ℝ F z (0,1)) := by
    funext z
    have h := (hf.differentiable (by simp) z).hasFDerivAt
    exact (h.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).deriv
  rw [eq]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

variable (p : SmoothPath c)

/-- A continuous derivative on a common compact rectangle bounds all
the time differences by the step size times one constant. -/
theorem rate {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n x, x ∈ p.I → ‖f (p.δ n,x) - f (0,x)‖ ≤ M * p.δ n := by
  obtain ⟨R,hR⟩ := p.small.bddAbove_range
  have up (n : ℕ) : p.δ n ≤ R := hR (mem_range_self n)
  have zero := (p.positive 0).le.trans (up 0)
  have hK : IsCompact (Icc 0 R ×ˢ p.I) := isCompact_Icc.prod p.compact
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (hf.continuous_fderiv (by simp)).continuousOn
  refine ⟨|M|,abs_nonneg _,?_⟩
  intro n x hx
  have lo : (0,x) ∈ Icc 0 R ×ˢ p.I := ⟨⟨le_rfl,zero⟩,hx⟩
  have hi : (p.δ n,x) ∈ Icc 0 R ×ˢ p.I := ⟨⟨(p.positive n).le,up n⟩,hx⟩
  have h := ((convex_Icc 0 R).prod p.convex).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hf.differentiable (by simp) z) hM lo hi
  have hv : ‖(p.δ n,x) - (0,x)‖ = p.δ n := by
    rw [Prod.norm_def]
    simp [Real.norm_eq_abs, abs_of_pos (p.positive n), max_eq_left (p.positive n).le]
  rw [hv] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (p.positive n).le)

theorem speed :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n x, x ∈ p.I →
      ‖p.U (p.δ n) x - x‖ ≤ M * p.δ n ∧
      ‖deriv (p.U (p.δ n)) x - 1‖ ≤ M * p.δ n ∧
      ‖deriv (deriv (p.U (p.δ n))) x‖ ≤ M * p.δ n := by
  have hd := spatial (f := fun t ↦ p.U t) p.smooth
  have he := spatial (f := fun t ↦ deriv (p.U t)) hd
  obtain ⟨A,hA,h₀⟩ := p.rate p.smooth
  obtain ⟨B,hB,h₁⟩ := p.rate hd
  obtain ⟨D,hD,h₂⟩ := p.rate he
  refine ⟨max A (max B D),hA.trans (le_max_left _ _),?_⟩
  intro n x hx
  have hz : ⇑(p.U 0) = id := funext p.initial
  have h0 := h₀ n x hx
  have h1 := h₁ n x hx
  have h2 := h₂ n x hx
  simp [hz] at h0 h1 h2
  have scale {u v : ℝ} (h : u ≤ v) := mul_le_mul_of_nonneg_right h (p.positive n).le
  exact ⟨h0.trans (scale (le_max_left _ _)),
    h1.trans (scale ((le_max_left _ _).trans (le_max_right _ _))),
    h2.trans (scale ((le_max_right _ _).trans (le_max_right _ _)))⟩

/-- Positivity of the Jacobian on the compact time-space rectangle
and stationarity elsewhere give one positive lower bound. -/
theorem lower :
    ∃ m : ℝ, 0 < m ∧ ∀ n x, m ≤ deriv (p.U (p.δ n)) x := by
  obtain ⟨R,hR⟩ := p.small.bddAbove_range
  have up (n : ℕ) : p.δ n ≤ R := hR (mem_range_self n)
  have zero := (p.positive 0).le.trans (up 0)
  let J := insert (0 : ℝ) p.I
  have hK : IsCompact (Icc 0 R ×ˢ J) := isCompact_Icc.prod (p.compact.insert 0)
  have ne : (Icc 0 R ×ˢ J).Nonempty := ⟨(0,0),⟨le_rfl,zero⟩,mem_insert _ _⟩
  have hd := spatial (f := fun t ↦ p.U t) p.smooth
  obtain ⟨z,_,hz⟩ := hK.exists_isMinOn ne hd.continuous.continuousOn
  refine ⟨min 1 (deriv (p.U z.1) z.2),lt_min one_pos (p.oriented _ _),?_⟩
  intro n x
  by_cases hx : x ∈ p.I
  · have h : (p.δ n,x) ∈ Icc 0 R ×ˢ J := ⟨⟨(p.positive n).le,up n⟩,mem_insert_of_mem _ hx⟩
    exact (min_le_right _ _).trans (hz h)
  have near : ⇑(p.U (p.δ n)) =ᶠ[𝓝 x] id := by
    filter_upwards [p.compact.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact p.outside _ _ hy
  rw [near.deriv_eq, (hasDerivAt_id x).deriv]
  exact min_le_left _ _

noncomputable def toFlow : Flow c where
  I := p.I
  compact := p.compact
  convex := p.convex
  U n := p.U (p.δ n)
  smooth n := (p.smooth.of_le (by simp : (1+1 : ℕ∞ω) ≤ ∞)).comp
    (contDiff_const (c := p.δ n) |>.prodMk contDiff_id)
  outside n := p.outside (p.δ n)
  δ := p.δ
  positive := p.positive
  small := p.small
  scale := p.scale
  m := p.lower.choose
  M := p.speed.choose
  lower := p.lower.choose_spec.1
  upper := p.speed.choose_spec.1
  oriented := p.lower.choose_spec.2
  speed := p.speed.choose_spec.2

end SmoothPath

/-- The transported label encodes exactly the test pulled through
the inverse flow and the scalar integral of the logarithmic shift. -/
def Carried (p : Flow c) (test : G → 𝓢(ℝ, ℂ)) (γ : ℂ) (g : G)
    (z : ℕ → G × ℂ) : Prop :=
  ∀ n, (∀ x, test (z n).1 x = test g (p.V n x)) ∧ (z n).2 = p.anomaly γ (test g) n

/-- Scalar test and free two-point inputs to the regularity argument.
The free one-current norm is bounded by the positive Fourier moment
with a fixed normalization. No moving-vector estimates are assumed. -/
structure Data (l : Transport F G) (r : Orbit G K B) (c : ℕ → ℂ) where
  path : SmoothPath c
  test : G → 𝓢(ℝ, ℂ)
  γ : ℂ
  κ : ℝ
  nonneg : 0 ≤ κ
  single : ∀ g h, ‖r.j g - r.j h‖^2 ≤ κ * positiveMoment (test g - test h)
  create : ∀ f, Carried path.toFlow test γ (l.pos f) (fun n ↦ l.create n f)
  annihilate : ∀ f, Carried path.toFlow test γ (l.neg f) (fun n ↦ l.annihilate n f)

/-- The free vector and its scalar shift together have a first-order
bound for either sign of frequency. -/
theorem Data.shiftBound (m : Data l r c) (Ψ : K) (g : G) {z : ℕ → G × ℂ}
    (tr : Carried m.path.toFlow m.test m.γ g z) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖r.shift Ψ (z n) - r.j g‖ ≤ M * m.path.toFlow.δ n := by
  obtain ⟨A,hA,hp⟩ := m.path.toFlow.momentBound (m.test g)
  obtain ⟨N,hN,hs⟩ := m.path.toFlow.anomalyBound m.γ (m.test g)
  refine ⟨Real.sqrt (m.κ*A) + N * ‖Ψ‖,by positivity,?_⟩
  intro n
  obtain ⟨f,e⟩ := tr n
  have v : ‖r.j (z n).1 - r.j g‖ ≤ Real.sqrt (m.κ*A) * m.path.toFlow.δ n := by
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (m.path.toFlow.positive _).le)).mp ?_
    rw [mul_pow, Real.sq_sqrt (mul_nonneg m.nonneg hA), mul_assoc]
    exact (m.single _ _).trans (mul_le_mul_of_nonneg_left (hp n _ f) m.nonneg)
  rw [Orbit.shift, e, add_sub_right_comm, add_mul]
  refine (norm_add_le _ _).trans (add_le_add v ?_)
  rw [norm_smul, mul_right_comm N]
  exact mul_le_mul_of_nonneg_right (hs n) (norm_nonneg _)

/-- The negative-frequency vector vanishes initially. The bounded
rescaled error then suffices for the adjoint probe argument. -/
theorem Data.regular (m : Data l r c) {Ψ : K} {C A : F → Module.End ℂ K}
    (laws : Laws l r Ψ C A) (vac : ∀ f, A f Ψ = 0) : Regular l r Ψ c := by
  constructor
  · intro f
    obtain ⟨M,_,bound⟩ := m.shiftBound Ψ _ (m.create f)
    have lim := m.path.toFlow.small.const_mul M
    rw [mul_zero] at lim
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) bound lim)
  · intro f
    obtain ⟨M,hM,bound⟩ := m.shiftBound Ψ _ (m.annihilate f)
    refine ⟨M,fun n ↦ ?_⟩
    have h := bound n
    rw [← laws.annihilate0, vac, sub_zero] at h
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (m.path.toFlow.scale n) hM).trans_eq (mul_one _)

/-- Interface for the free representation in the stress comparison. -/
theorem regular {q : Field F K} (laws : Laws l r q.Ω q.C q.A) (m : Data l r c) :
    Regular l r q.Ω c :=
  m.regular laws q.vac
end AreaAlgebra.CurrentRegular
