import AreaAlgebra.BinaryArea
import AreaAlgebra.Population
import AreaAlgebra.Window
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ZetaValues

/-!
# Energy from nested cuts

The spectral theorem supplies positive finite measures, the sine
operators and bounded functions of energy. The radial argument starts
from a commutator bound for separated cuts. It uses no first-moment
assumption. The Fourier argument starts from a uniform bound along each
ray and controls the subtracted test by the energy of the vacuum vector.

For two binary observables, use the projection law, the central bit
cost and the cone estimate together with the scalar response and
loss calculation in the companion module BinaryArea.
-/

open Filter Topology Real MeasureTheory

namespace AreaAlgebra.NestedCuts

/-! ## Spectral averaging and the first moment -/

/-- Continuous form of the time-averaged sine kernel. -/
noncomputable def kernel (x : ℝ) : ℝ := x/2 * sinc (x/2)^2

theorem kernelFormula (x : ℝ) : kernel x = (1-cos x)/x := by
  by_cases hx : x = 0
  · simp [hx, kernel]
  rw [kernel, sinc_of_ne_zero (by positivity : x/2 ≠ 0), div_pow, sin_sq_eq_half_sub,
    show 2*(x/2) = x by ring]
  field_simp

theorem kernelBounds (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ kernel x ∧ kernel x ≤ 1 ∧ kernel x ≤ x/2 := by
  refine ⟨by unfold kernel; positivity, ?_, ?_⟩
  · rcases hx.eq_or_lt with h|h
    · simp [← h, kernel]
    rw [kernelFormula, div_le_iff₀ h, one_mul]
    have hc := abs_cos_sub_cos_le 0 x
    rw [cos_zero, zero_sub, abs_neg, abs_of_nonneg hx] at hc
    exact (le_abs_self _).trans hc
  · have hs := pow_le_pow_left₀ (abs_nonneg _) (abs_sinc_le_one (x/2)) 2
    rw [sq_abs, one_pow] at hs
    exact mul_le_of_le_one_right (by positivity) hs

/-- Twice the time-averaged sine kernel divided by the observation time,
extended at zero to the energy x. -/
noncomputable def slope (T x : ℝ) : ℝ := x * sinc (T*x/2)^2

theorem slopeFormula (T x : ℝ) (ht : 0 < T) :
    slope T x = 2 * kernel (T*x) / T := by
  unfold slope kernel
  field_simp

theorem slopeBounds (T x : ℝ) (ht : 0 < T) (hx : 0 ≤ x) :
    0 ≤ slope T x ∧ slope T x ≤ 2/T ∧ slope T x ≤ x := by
  rw [slopeFormula T x ht]
  obtain ⟨hn, hu, hl⟩ := kernelBounds _ (mul_nonneg ht.le hx)
  refine ⟨by positivity, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (by linarith only [hu]) ht.le
  · rw [div_le_iff₀ ht]
    linarith only [hl]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Twice the averaged sine response per unit time. -/
noncomputable def rate (μ : Measure Ω) (ω : Ω → ℝ) (T : ℝ) : ℝ :=
  ∫ a, slope T (ω a) ∂μ

/-- The companion squared-kernel response with the same normalization. -/
noncomputable def remainder (μ : Measure Ω) (ω : Ω → ℝ) (T : ℝ) : ℝ :=
  ∫ a, slope T (ω a) * kernel (T * ω a) ∂μ

theorem rateFormulas (μ : Measure Ω) (ω : Ω → ℝ) (T : ℝ) (ht : 0 < T) :
    rate μ ω T = 2 * (∫ a, kernel (T * ω a) ∂μ) / T ∧
    remainder μ ω T = 2 * (∫ a, kernel (T * ω a)^2 ∂μ) / T := by
  unfold rate remainder
  simp_rw [slopeFormula T _ ht, div_mul_eq_mul_div, mul_assoc, ← sq,
    integral_div, integral_const_mul]
  constructor <;> trivial

variable {μ : Measure Ω}

section

variable [IsFiniteMeasure μ] {ω : Ω → ℝ}

theorem slopeIntegrable (hm : Measurable ω) (hp : ∀ᵐ a ∂μ, 0 ≤ ω a)
    {T : ℝ} (ht : 0 < T) : Integrable (fun a ↦ slope T (ω a)) μ := by
  have hc : Continuous (slope T) := by unfold slope; fun_prop
  refine Integrable.of_bound (hc.measurable.comp hm).aestronglyMeasurable (2/T) ?_
  filter_upwards [hp] with a ha
  obtain ⟨h0,h1,_⟩ := slopeBounds T _ ht ha
  simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg h0] using h1

/-- Fatou's lemma at zero elapsed time, including the conclusion that
the spectral first moment is finite. -/
theorem firstMoment {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated]
    (hl₀ : l ≤ 𝓝[>] 0) (hm : Measurable ω) (hp : ∀ᵐ a ∂μ, 0 ≤ ω a)
    {d : ℝ → ℝ} {D : ℝ} (hd : Tendsto d l (𝓝 D)) (hD : 0 ≤ D)
    (h : ∀ᶠ T in l, rate μ ω T ≤ d T) :
    Integrable ω μ ∧ (∫ a, ω a ∂μ) ≤ D := by
  let F (T : ℝ) (a : Ω) := ENNReal.ofReal (slope T (ω a))
  have hf (T : ℝ) : AEMeasurable (F T) μ := by
    have hc : Continuous (slope T) := by unfold slope; fun_prop
    exact (ENNReal.continuous_ofReal.measurable.comp (hc.measurable.comp hm)).aemeasurable
  have hl (a : Ω) : liminf (fun T ↦ F T a) l = ENNReal.ofReal (ω a) := by
    have hc : Continuous (fun T ↦ slope T (ω a)) := by unfold slope; fun_prop
    have hlim : Tendsto (fun T ↦ slope T (ω a)) l (𝓝 (ω a)) := by
      simpa [slope] using (hc.tendsto 0).mono_left (hl₀.trans nhdsWithin_le_nhds)
    exact (ENNReal.tendsto_ofReal hlim).liminf_eq
  have hb : (∫⁻ a, ENNReal.ofReal (ω a) ∂μ) ≤ ENNReal.ofReal D := by
    calc
      _ = ∫⁻ a, liminf (fun T ↦ F T a) l ∂μ := lintegral_congr fun a ↦ (hl a).symm
      _ ≤ liminf (fun T ↦ ∫⁻ a, F T a ∂μ) l := lintegral_liminf_le' hf
      _ ≤ liminf (fun T ↦ ENNReal.ofReal (d T)) l := by
        refine liminf_le_liminf ?_
        have ht₀ : ∀ᶠ T in l, 0 < T := hl₀ self_mem_nhdsWithin
        filter_upwards [ht₀, h] with T ht hT
        have h0 : 0 ≤ᵐ[μ] fun a ↦ slope T (ω a) :=
          hp.mono fun _ ha ↦ (slopeBounds T _ ht ha).1
        exact (ofReal_integral_eq_lintegral_ofReal (slopeIntegrable hm hp ht) h0).symm.le.trans
          (ENNReal.ofReal_le_ofReal hT)
      _ = _ := (ENNReal.tendsto_ofReal hd).liminf_eq
  have hi : Integrable ω μ :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hp).mpr
      (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp] at hb
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff hD).mp hb⟩

private theorem sineIntegral (T x : ℝ) (ht : 0 < T) :
    (∫ t in Set.Ioc 0 T, sin (t*x)) = T * kernel (T*x) := by
  rw [← intervalIntegral.integral_of_le ht.le]
  by_cases hx : x = 0
  · simp [hx, kernel]
  rw [intervalIntegral.integral_comp_mul_right sin hx, integral_sin, zero_mul,
    cos_zero, smul_eq_mul, kernelFormula]
  field_simp

private theorem sineAverage (hm : Measurable ω) {T : ℝ} (ht : 0 < T) :
    IntegrableOn (fun t ↦ ∫ a, sin (t * ω a) ∂μ) (Set.Ioc 0 T) ∧
    (∫ t in Set.Ioc 0 T, ∫ a, sin (t * ω a) ∂μ) = T * ∫ a, kernel (T * ω a) ∂μ := by
  have hi : Integrable (Function.uncurry (fun t a ↦ sin (t * ω a)))
      ((volume.restrict (Set.Ioc 0 T)).prod μ) := by
    refine Integrable.of_bound
      ((measurable_fst.mul (hm.comp measurable_snd)).sin.aestronglyMeasurable) 1 ?_
    exact Eventually.of_forall fun _ ↦ (Real.norm_eq_abs _).le.trans (abs_sin_le_one _)
  have he : (∫ t in Set.Ioc 0 T, ∫ a, sin (t * ω a) ∂μ) =
      T * ∫ a, kernel (T * ω a) ∂μ := by
    rw [integral_integral_swap hi, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun a ↦ sineIntegral T (ω a) ht)
  exact ⟨hi.integral_prod_left, he⟩

/-- Average the instantaneous sine estimate. The bounded sine kernel
allows integration in either order before any moment is known finite. -/
theorem sineRate (hm : Measurable ω) {d T : ℝ} (ht : 0 < T)
    (h : ∀ t ∈ Set.Ioc 0 T, (∫ a, sin (t * ω a) ∂μ) ≤ d*t) :
    rate μ ω T ≤ d := by
  obtain ⟨hi, he⟩ := sineAverage (μ := μ) hm ht
  have hc : Continuous (fun t : ℝ ↦ d*t) := by fun_prop
  have hb := setIntegral_mono_on (f := fun t ↦ ∫ a, sin (t * ω a) ∂μ)
    hi hc.integrableOn_Ioc measurableSet_Ioc h
  rw [he, ← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_const_mul, integral_id] at hb
  rw [(rateFormulas μ ω T ht).1, div_le_iff₀ ht]
  apply le_of_mul_le_mul_left _ ht
  linarith only [hb]

/-- A one-sided small-time sine bound suffices to control the energy. -/
theorem sineEnergy (hm : Measurable ω) (hp : ∀ᵐ a ∂μ, 0 ≤ ω a)
    {χ : ℝ} (hχ : 0 ≤ χ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0:ℝ),
      (∫ a, sin (t * ω a) ∂μ) ≤ (χ+ε)*t) :
    Integrable ω μ ∧ (∫ a, ω a ∂μ) ≤ χ := by
  have hb (ε : ℝ) (hε : 0 < ε) : Integrable ω μ ∧ (∫ a, ω a ∂μ) ≤ χ+ε := by
    refine firstMoment le_rfl hm hp tendsto_const_nhds (by positivity) ?_
    obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h ε hε)
    filter_upwards [Ioo_mem_nhdsGT hb] with T ht
    exact sineRate hm ht.1 fun t hT ↦ hsub ⟨hT.1,hT.2.trans_lt ht.2⟩
  exact ⟨(hb 1 zero_lt_one).1, le_of_forall_pos_le_add fun ε hε ↦ (hb ε hε).2⟩

/-! ## A sequence of radii at the critical modulus -/

/-- The nonnegative squared-kernel rate is at most the ordinary rate. -/
theorem remainderBounds (hm : Measurable ω) (hp : ∀ᵐ a ∂μ, 0 ≤ ω a)
    {T : ℝ} (ht : 0 < T) :
    0 ≤ remainder μ ω T ∧ remainder μ ω T ≤ rate μ ω T := by
  let R (x : ℝ) := slope T x * kernel (T*x)
  have hc : Continuous R := by unfold R slope kernel; fun_prop
  have hb : ∀ᵐ a ∂μ, 0 ≤ R (ω a) ∧ R (ω a) ≤ slope T (ω a) := by
    filter_upwards [hp] with a ha
    obtain ⟨hn, hu, _⟩ := kernelBounds _ (mul_nonneg ht.le ha)
    have h0 := (slopeBounds T _ ht ha).1
    exact ⟨mul_nonneg h0 hn, mul_le_of_le_one_right h0 hu⟩
  have hi := slopeIntegrable hm hp ht
  have hr : Integrable (fun a ↦ R (ω a)) μ := by
    refine hi.mono' (hc.measurable.comp hm).aestronglyMeasurable ?_
    filter_upwards [hb] with a ha
    simpa only [Real.norm_eq_abs, abs_of_nonneg ha.1] using ha.2
  exact ⟨integral_nonneg_of_ae (hb.mono fun _ ha ↦ ha.1),
    integral_mono_ae hr hi (hb.mono fun _ ha ↦ ha.2)⟩

omit [IsFiniteMeasure μ] in
/-- Once the first moment is known finite, the squared-kernel rate
vanishes by dominated convergence. -/
theorem remainderLimit (hm : Measurable ω) (hp : ∀ᵐ a ∂μ, 0 ≤ ω a)
    (hi : Integrable ω μ) : Tendsto (remainder μ ω) (𝓝[>] 0) (𝓝 0) := by
  let R (T x : ℝ) := slope T x * kernel (T*x)
  have hl : Tendsto (remainder μ ω) (𝓝[>] 0) (𝓝 (∫ _ : Ω, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun T a ↦ R T (ω a)) ω ?_ ?_ hi ?_
    · refine Eventually.of_forall fun T ↦ ?_
      have hc : Continuous (R T) := by unfold R slope kernel; fun_prop
      exact (hc.measurable.comp hm).aestronglyMeasurable
    · have hpT : ∀ᶠ T in 𝓝[>] (0:ℝ), 0 < T := self_mem_nhdsWithin
      filter_upwards [hpT] with T ht
      filter_upwards [hp] with a ha
      obtain ⟨hn, hu, _⟩ := kernelBounds _ (mul_nonneg ht.le ha)
      obtain ⟨h0, _, hs⟩ := slopeBounds T _ ht ha
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 hn)]
      exact (mul_le_of_le_one_right h0 hu).trans hs
    · refine Eventually.of_forall fun a ↦ ?_
      have hc : Continuous (fun T ↦ R T (ω a)) := by unfold R slope kernel; fun_prop
      simpa [R, kernel] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa only [integral_zero] using hl

/-- At the critical radial modulus, the norm comparison initially gives
only a square-root error. A first pass through Fatou makes the energy
finite. A second pass then recovers the sharp bound χ independently of C.
The filter may be supported on a sequence of positive times. -/
theorem criticalRadius {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated]
    (hl₀ : l ≤ 𝓝[>] 0) (hm : Measurable ω) (hp : ∀ᵐ a ∂μ, 0 ≤ ω a)
    {d : ℝ → ℝ} {χ C : ℝ} (hd : Tendsto d l (𝓝 χ)) (hχ : 0 ≤ χ)
    (h : ∀ᶠ T in l, rate μ ω T ≤ d T + C*√(remainder μ ω T)) :
    Integrable ω μ ∧ (∫ a, ω a ∂μ) ≤ χ := by
  have hrough : ∀ᶠ T in l, rate μ ω T ≤ 2*d T + C^2 := by
    have ht₀ : ∀ᶠ T in l, 0 < T := hl₀ self_mem_nhdsWithin
    filter_upwards [ht₀, h] with T ht hT
    obtain ⟨hr, hr'⟩ := remainderBounds hm hp ht
    nlinarith only [hT, hr', Real.sq_sqrt hr, sq_nonneg (C-√(remainder μ ω T))]
  have hi := (firstMoment hl₀ hm hp ((hd.const_mul 2).add_const (C^2))
    (by positivity) hrough).1
  have hl := hd.add (((remainderLimit hm hp hi).mono_left hl₀).sqrt.const_mul C)
  exact firstMoment hl₀ hm hp (by simpa using hl) hχ h

/-- One-sided radial differences along a sequence. The hypotheses on
the sine orbit Y give its diagonal spectral pairing and the squared
norm of its integral. The displacement need only be O(√T). -/
theorem discreteEnergy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated]
    (hl₀ : l ≤ 𝓝[>] 0) (hm : Measurable ω) (hp : ∀ᵐ r ∂μ, 0 ≤ ω r)
    (a : H) (x Y : ℝ → H) (hY : Continuous Y)
    (hs : ∀ t, inner ℝ a (Y t) = ∫ r, sin (t * ω r) ∂μ)
    (hn : ∀ T : ℝ, 0 < T →
      ‖∫ t in (0:ℝ)..T, Y t‖^2 = T^2 * ∫ r, kernel (T * ω r)^2 ∂μ)
    {d : ℝ → ℝ} {χ C : ℝ} (hd : Tendsto d l (𝓝 χ)) (hχ : 0 ≤ χ)
    (hclose : ∀ᶠ T in l, ‖a-x T‖ ≤ C*√T)
    (hfar : ∀ᶠ T in l, ∀ t ∈ Set.Ioo 0 T, inner ℝ (x T) (Y t) ≤ d T*t) :
    Integrable ω μ ∧ (∫ r, ω r ∂μ) ≤ χ := by
  refine criticalRadius (C := C*√2) hl₀ hm hp hd hχ ?_
  have hpos : ∀ᶠ T in l, 0 < T := hl₀ self_mem_nhdsWithin
  filter_upwards [hpos, hclose, hfar] with T ht hc hcmp
  let z := ∫ t in (0:ℝ)..T, Y t
  have he (v : H) : inner ℝ v z = ∫ t in (0:ℝ)..T, inner ℝ v (Y t) := by
    exact ((innerSL ℝ v).intervalIntegral_comp_comm (hY.intervalIntegrable 0 T)).symm
  have hmain : inner ℝ a z = T * ∫ r, kernel (T * ω r) ∂μ := by
    rw [he, intervalIntegral.integral_of_le ht.le]
    simp_rw [hs]
    exact (sineAverage (μ := μ) hm ht).2
  have hcross : inner ℝ (x T) z ≤ d T*(T^2/2) := by
    have hc₁ := (continuous_const.inner hY : Continuous (fun t ↦ inner ℝ (x T) (Y t)))
    have hc₂ : Continuous (fun t ↦ d T*t) := by fun_prop
    have hb := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) ht.le
      (hc₁.intervalIntegrable _ _) (hc₂.intervalIntegrable _ _) hcmp
    rw [intervalIntegral.integral_const_mul, integral_id, zero_pow (by decide : 2 ≠ 0),
      sub_zero] at hb
    exact (he _).trans_le hb
  have hdiff := (real_inner_le_norm (a-x T) z).trans
    (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  rw [inner_sub_left, hmain] at hdiff
  have heq : 2*√T*‖z‖/T^2 = √2*√(remainder μ ω T) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt ht.le, mul_pow, Real.sq_sqrt
      (by norm_num : (0:ℝ) ≤ 2), Real.sq_sqrt (remainderBounds hm hp ht).1,
      (rateFormulas μ ω T ht).2, show ‖z‖^2 = _ from hn T ht]
    field_simp
  rw [mul_assoc C, ← heq, (rateFormulas μ ω T ht).1]
  field_simp
  linarith only [hdiff, hcross]

end

/-! ## The commutator in the vacuum state -/

section

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Difference of forward and backward translates of a centered area. -/
noncomputable def translatedDifference (B U : K →L[ℂ] K) : K →L[ℂ] K :=
  U.comp (B.comp U.adjoint) - U.adjoint.comp (B.comp U)

/-- The factor 4 in the commutator slope. The vector y is the sine
of the time generator applied to the second centered vacuum vector. -/
theorem commutator (o y : K) (A B U : K →L[ℂ] K) (ha : IsSelfAdjoint A)
    (hb : IsSelfAdjoint B) (ho : U o = o) (ho' : U.adjoint o = o)
    (hs : U (B o) - U.adjoint (B o) = (2*Complex.I) • y) :
    inner ℂ o (A (translatedDifference B U o) - translatedDifference B U (A o)) =
      ((4 * (inner ℂ (A o) y).re : ℝ) : ℂ) * Complex.I := by
  let D := translatedDifference B U
  have hd : D.adjoint = D := by
    simp [D, translatedDifference, ContinuousLinearMap.adjoint_comp, hb.adjoint_eq,
      ContinuousLinearMap.comp_assoc]
  have hD : D o = (2*Complex.I) • y := by simpa [D, translatedDifference, ho, ho'] using hs
  change inner ℂ o (A (D o) - D (A o)) = _
  rw [inner_sub_right, ← A.adjoint_inner_left, ha.adjoint_eq,
    ← D.adjoint_inner_left (A o) o, hd, ← inner_conj_symm (D o) (A o),
    Complex.sub_conj, hD, inner_smul_right]
  congr 2
  simp [Complex.mul_im, Complex.mul_re]
  ring

/-- Faithfulness on the common parent promotes coincidence of two
vacuum vectors to equality of the operators themselves. -/
theorem faithfulEquality (o : K) (M : Submodule ℂ (K →L[ℂ] K)) (A B : K →L[ℂ] K)
    (ha : A ∈ M) (hb : B ∈ M)
    (hfaithful : ∀ L ∈ M, inner ℂ o (L.adjoint (L o)) = 0 → L = 0)
    (he : A o = B o) : A = B := by
  refine sub_eq_zero.mp (hfaithful _ (M.sub_mem ha hb) ?_)
  simp [he]

end

/-! ## Averaging a continuum of radial cuts -/

/-- Extend the radial densities by zero outside their interval. -/
private noncomputable def strip (t : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  {z : ℝ × ℝ | |z.1-z.2| ≤ t}.indicator (fun z ↦ f z.1) p

private theorem stripMass (t : ℝ) (ht : 0 ≤ t) (f : ℝ → ℝ) (hf : Integrable f) :
    Integrable (strip t f) (volume.prod volume) ∧
    (∫ p, strip t f p ∂volume.prod volume) = 2*t*(∫ r, f r) := by
  have he (r : ℝ) : (fun s : ℝ ↦ strip t f (r,s)) =
      (Set.Icc (r-t) (r+t)).indicator (fun _ ↦ f r) := by
    funext s
    simp only [strip, Set.indicator_apply, Set.mem_ofPred, Set.mem_Icc]
    simp only [show |r-s| ≤ t ↔ r-t ≤ s ∧ s ≤ r+t by
      rw [abs_le]
      constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith]
  have hmass (r c : ℝ) :
      (∫ s, (Set.Icc (r-t) (r+t)).indicator (fun _ ↦ c) s) = 2*t*c := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc,
      max_eq_left (by linarith), smul_eq_mul]
    ring
  have hm : AEStronglyMeasurable (strip t f) (volume.prod volume) :=
    hf.aestronglyMeasurable.comp_fst.indicator
      (isClosed_le (continuous_fst.sub continuous_snd).abs continuous_const).measurableSet
  have hi : Integrable (strip t f) (volume.prod volume) := by
    refine (integrable_prod_iff hm).mpr ⟨Eventually.of_forall fun r ↦ ?_, ?_⟩
    · rw [he r]
      have hfin : volume (Set.Icc (r-t) (r+t)) ≠ ⊤ := by
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_ne_top
      exact (integrableOn_const hfin).integrable_indicator measurableSet_Icc
    · have hnorm (r : ℝ) : (∫ s, ‖strip t f (r,s)‖) = 2*t*‖f r‖ := by
        convert hmass r ‖f r‖ using 1
        apply integral_congr_ae
        exact Eventually.of_forall fun s ↦ (congrArg norm (congrFun (he r) s)).trans
          (norm_indicator_eq_indicator_norm _ _)
      simp_rw [hnorm]
      exact hf.norm.const_mul _
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  dsimp only
  rw [he r]
  exact hmass _ _

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- At fixed time, compare the double radial integral to its separated
part. Young's inequality on the strip uses an arbitrary positive scale b
and integrates each squared norm against a slice of length 2t. -/
theorem radialStrip [CompleteSpace H] (A B : ℝ → H)
    (g : ℝ → ℝ) (χ t b : ℝ) (hχ : 0 ≤ χ) (ht : 0 < t) (hb : 0 < b)
    (hg : Integrable g) (hg₀ : ∀ r, 0 ≤ g r) (hg₁ : ∫ r, g r = 1)
    (ha : Integrable A) (hs : Integrable B)
    (ha₂ : Integrable (fun r ↦ ‖A r‖^2)) (hs₂ : Integrable (fun r ↦ ‖B r‖^2))
    (hfar : ∀ r s, t < |r-s| → inner ℝ (A r) (B s) ≤ χ*t*(g r*g s)) :
    inner ℝ (∫ r, A r) (∫ s, B s) ≤
      (χ + b*(∫ r, ‖A r‖^2) + (∫ s, ‖B s‖^2)/b)*t := by
  let L : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  have hI : Integrable (fun p ↦ L (A p.1) (B p.2)) (volume.prod volume) :=
    ha.op_fst_snd (by fun_prop) ⟨‖L‖, L.le_opNorm₂⟩ hs
  obtain ⟨hA, eA⟩ := stripMass t ht.le _ ha₂
  obtain ⟨hB, eB⟩ := stripMass t ht.le _ hs₂
  have hG := (hg.mul_prod hg).const_mul (χ*t)
  have hL := hA.const_mul (b/2)
  have hR := hB.swap.const_mul (1/(2*b))
  have hbound : (fun p ↦ L (A p.1) (B p.2)) ≤ᵐ[volume.prod volume]
      fun p ↦ χ*t*(g p.1*g p.2) + b/2*strip t (fun r ↦ ‖A r‖^2) p +
        1/(2*b)*strip t (fun s ↦ ‖B s‖^2) p.swap := by
    refine Eventually.of_forall fun p ↦ ?_
    dsimp only [L, innerSL_apply_apply]
    by_cases h : |p.1-p.2| ≤ t
    · have h' : |p.2-p.1| ≤ t := (abs_sub_comm _ _).le.trans h
      simp only [strip, Set.indicator_apply, Set.mem_ofPred, Prod.fst_swap,
        Prod.snd_swap, ite_eq_left h, ite_eq_left h']
      have h0 := mul_nonneg (mul_nonneg hχ ht.le) (mul_nonneg (hg₀ p.1) (hg₀ p.2))
      apply (real_inner_le_norm _ _).trans
      apply le_of_mul_le_mul_left _ (show 0 < 2*b by positivity)
      field_simp
      nlinarith only [sq_nonneg (b*‖A p.1‖-‖B p.2‖), mul_nonneg hb.le h0]
    · have h' : ¬|p.2-p.1| ≤ t := by rw [abs_sub_comm]; exact h
      simp only [strip, Set.indicator_apply, Set.mem_ofPred, Prod.fst_swap,
        Prod.snd_swap, ite_eq_right h, ite_eq_right h', mul_zero, add_zero]
      exact hfar _ _ (lt_of_not_ge h)
  have h := integral_mono_ae hI ((hG.add hL).add hR) hbound
  rw [integral_prod_bilin L ha hs, integral_add' (hG.add hL) hR, integral_add' hG hL] at h
  simp only [Function.comp_apply] at h
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    integral_prod_mul, hg₁, eA, integral_prod_swap, eB] at h
  refine h.trans_eq ?_
  field_simp

/-- Take the strong limit of the sine operator inside the radial
square norm, then let the strip scale shrink. A is the vector density
including the probability weight g. -/
theorem radialAverage [CompleteSpace H] (A : ℝ → H) (g : ℝ → ℝ)
    (S : ℝ → H →L[ℝ] H) (χ : ℝ) (hχ : 0 ≤ χ) (hg : Integrable g)
    (hg₀ : ∀ r, 0 ≤ g r) (hg₁ : ∫ r, g r = 1) (ha : Integrable A)
    (ha₂ : Integrable (fun r ↦ ‖A r‖^2))
    (hs : ∀ t y, ‖S t y‖ ≤ ‖y‖) (hsc : ∀ y, Tendsto (fun t ↦ S t y) (𝓝[>] 0) (𝓝 0))
    (hfar : ∀ t, 0 < t → ∀ r s, t < |r-s| → inner ℝ (A r) (S t (A s)) ≤ χ*t*(g r*g s))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), inner ℝ (∫ r, A r) (S t (∫ r, A r)) ≤ (χ+ε)*t := by
  let R (t s : ℝ) := ‖S t (A s)‖^2
  have hm (t : ℝ) : AEStronglyMeasurable (R t) volume :=
    ((S t).integrable_comp ha).aestronglyMeasurable.norm.pow 2
  have hr (t s : ℝ) : ‖R t s‖ ≤ ‖A s‖^2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hs t _) 2
  have hlim : Tendsto (fun t ↦ ∫ s, R t s) (𝓝[>] 0) (𝓝 0) := by
    have hl := tendsto_integral_filter_of_dominated_convergence
      (l := 𝓝[>] (0:ℝ)) (F := R) (f := fun _ ↦ (0:ℝ)) _
      (Eventually.of_forall hm) (Eventually.of_forall fun t ↦ Eventually.of_forall (hr t))
      ha₂ (Eventually.of_forall fun s ↦ by simpa [R] using (hsc (A s)).norm.pow 2)
    simpa only [integral_zero] using hl
  let M := ∫ r, ‖A r‖^2
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ sq_nonneg _
  let b := ε / (2*(M+1))
  have hb : 0 < b := by unfold b; positivity
  have hbM : b*M ≤ ε/2 := by
    unfold b
    field_simp
    linarith
  have hT : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [hT, hlim.eventually_lt_const (by positivity : 0 < ε/2*b)] with t ht ht'
  have he := radialStrip A (fun s ↦ S t (A s)) g χ t b hχ ht hb hg hg₀ hg₁ ha
    ((S t).integrable_comp ha) ha₂ (ha₂.mono' (hm t) (Eventually.of_forall (hr t))) (hfar t ht)
  rw [(S t).integral_comp_comm ha] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ ht.le)
  change χ+b*M+(∫ s, R t s)/b ≤ χ+ε
  linarith only [hbM, (div_lt_iff₀ hb).mpr ht']

/-- Averaging with probability densities supported in shrinking left
neighborhoods preserves weak convergence of the radial vector field. -/
theorem weakAverage [CompleteSpace H] {ι : Type*} {l : Filter ι}
    (v : ℝ → H) (a : H)
    (hweak : ∀ y, Tendsto (fun r ↦ inner ℝ (v r) y) (𝓝[<] 1) (𝓝 (inner ℝ a y)))
    (g : ι → ℝ → ℝ) (hg : ∀ i, Integrable (g i)) (hg₀ : ∀ i r, 0 ≤ g i r)
    (hg₁ : ∀ i, (∫ r, g i r) = 1) (ha : ∀ i, Integrable (fun r ↦ g i r • v r))
    (hshrinks : ∀ d : ℝ, d < 1 → ∀ᶠ i in l, ∀ r, g i r ≠ 0 → r ∈ Set.Ioo d 1)
    (y : H) :
    Tendsto (fun i ↦ inner ℝ (∫ r, g i r • v r) y) l (𝓝 (inner ℝ a y)) := by
  let L : H →L[ℝ] ℝ := innerSLFlip ℝ y
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨d,hd,hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (Metric.tendsto_nhds.mp (hweak y) (ε/2) (by positivity))
  filter_upwards [hshrinks d hd] with i hi
  change dist (L (∫ r, g i r • v r)) (L a) < ε
  rw [dist_eq_norm, ← L.integral_comp_comm (ha i)]
  have he : (∫ r, g i r * L a) = L a := by rw [integral_mul_const, hg₁, one_mul]
  conv_lhs => rhs; rhs; rw [← he]
  rw [← integral_sub (L.integrable_comp (ha i)) ((hg i).mul_const _)]
  refine lt_of_le_of_lt (norm_integral_le_integral_norm _) ?_
  have hI := ((L.integrable_comp (ha i)).sub ((hg i).mul_const (L a))).norm
  refine lt_of_le_of_lt (integral_mono_ae hI ((hg i).mul_const (ε/2)) ?_) ?_
  · refine Eventually.of_forall fun r ↦ ?_
    change ‖L (g i r • v r) - g i r * L a‖ ≤ g i r * (ε/2)
    rw [map_smul, smul_eq_mul, ← mul_sub, norm_mul, Real.norm_of_nonneg (hg₀ i r)]
    by_cases hz : g i r = 0
    · simp [hz]
    have h : dist (L (v r)) (L a) < ε/2 := hsub (hi r hz)
    rw [dist_eq_norm] at h
    exact mul_le_mul_of_nonneg_left h.le (hg₀ i r)
  · rw [integral_mul_const, hg₁, one_mul]
    linarith

/-- Pass from radially averaged vectors to a weak limiting cut. The
positive bounded spectral multipliers are the square roots of slope T.
First use Fatou on each average. Then pass each bounded multiplier
through the weak limit, and use Fatou again on the limiting vector. -/
theorem weakCut [CompleteSpace H] {ι : Type*} {l : Filter ι} [l.NeBot]
    (x : ι → H) (a : H) (hweak : ∀ y, Tendsto (fun i ↦ inner ℝ (x i) y) l (𝓝 (inner ℝ a y)))
    (σ : H → Measure Ω) [∀ z, IsFiniteMeasure (σ z)] (hm : Measurable ω)
    (hp : ∀ z, ∀ᵐ r ∂σ z, 0 ≤ ω r) (A : ℝ → H →L[ℝ] H)
    (hspec : ∀ T, 0 < T → ∀ z, rate (σ z) ω T = ‖A T z‖^2)
    (d : ι → ℝ) (χ : ℝ) (hχ : 0 ≤ χ) (hd : ∀ i, 0 ≤ d i)
    (hlim : Tendsto d l (𝓝 χ))
    (h : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0:ℝ),
      (∫ r, sin (t * ω r) ∂σ (x i)) ≤ (d i + ε)*t) :
    Integrable ω (σ a) ∧ (∫ r, ω r ∂σ a) ≤ χ := by
  refine firstMoment le_rfl hm (hp a) tendsto_const_nhds hχ ?_
  have ht₀ : ∀ᶠ T in 𝓝[>] (0:ℝ), 0 < T := self_mem_nhdsWithin
  filter_upwards [ht₀] with T ht
  rw [hspec T ht a]
  have hb (i : ι) : ‖A T (x i)‖^2 ≤ d i := by
    obtain ⟨hi, he⟩ := sineEnergy hm (hp (x i)) (hd i) (h i)
    rw [← hspec T ht (x i)]
    refine (integral_mono_of_nonneg ?_ hi ?_).trans he
    · exact (hp _).mono fun _ hz ↦ (slopeBounds T _ ht hz).1
    · exact (hp _).mono fun _ hz ↦ (slopeBounds T _ ht hz).2.2
  have hw := hweak ((A T).adjoint (A T a))
  simp only [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq] at hw
  have h2 : 2*‖A T a‖^2 ≤ χ + ‖A T a‖^2 := by
    refine le_of_tendsto_of_tendsto (hw.const_mul 2) (hlim.add_const _) ?_
    refine Eventually.of_forall fun i ↦ ?_
    have hn := sq_nonneg ‖A T (x i) - A T a‖
    rw [norm_sub_sq_real] at hn
    linarith only [hn, hb i]
  linarith only [h2]

/-- The nested-cut energy theorem. S is the sine of the time generator,
A its bounded square-root slope multiplier. The three spectral inputs
are the positive energies, the sine identity and the norm identity.
The separated estimate hfar is used only at strictly nested cuts. -/
theorem nestedEnergy [CompleteSpace H] {ι : Type*} {l : Filter ι} [l.NeBot]
    (v : ℝ → H) (a : H)
    (hweak : ∀ y, Tendsto (fun r ↦ inner ℝ (v r) y) (𝓝[<] 1) (𝓝 (inner ℝ a y)))
    (g : ι → ℝ → ℝ) (hg : ∀ i, Integrable (g i)) (hg₀ : ∀ i r, 0 ≤ g i r)
    (hg₁ : ∀ i, (∫ r, g i r) = 1) (ha : ∀ i, Integrable (fun r ↦ g i r • v r))
    (ha₂ : ∀ i, Integrable (fun r ↦ ‖g i r • v r‖^2))
    (hshrinks : ∀ d : ℝ, d < 1 → ∀ᶠ i in l, ∀ r, g i r ≠ 0 → r ∈ Set.Ioo d 1)
    (σ : H → Measure Ω) [∀ z, IsFiniteMeasure (σ z)] (hm : Measurable ω)
    (hp : ∀ z, ∀ᵐ r ∂σ z, 0 ≤ ω r) (S A : ℝ → H →L[ℝ] H)
    (hs : ∀ t y, ‖S t y‖ ≤ ‖y‖) (hsc : ∀ y, Tendsto (fun t ↦ S t y) (𝓝[>] 0) (𝓝 0))
    (hsine : ∀ t z, (∫ r, sin (t * ω r) ∂σ z) = inner ℝ z (S t z))
    (hspec : ∀ T, 0 < T → ∀ z, rate (σ z) ω T = ‖A T z‖^2)
    (d : ι → ℝ) (χ : ℝ) (hχ : 0 ≤ χ) (hd : ∀ i, 0 ≤ d i)
    (hlim : Tendsto d l (𝓝 χ))
    (hfar : ∀ i t, 0 < t → ∀ r s, g i r ≠ 0 → g i s ≠ 0 → t < |r-s| →
      inner ℝ (v r) (S t (v s)) ≤ d i*t) :
    Integrable ω (σ a) ∧ (∫ r, ω r ∂σ a) ≤ χ := by
  refine weakCut (fun i ↦ ∫ r, g i r • v r) a
    (weakAverage v a hweak g hg hg₀ hg₁ ha hshrinks) σ hm hp A hspec d χ hχ hd hlim ?_
  intro i ε hε
  simp_rw [hsine]
  refine radialAverage (fun r ↦ g i r • v r) (g i) S (d i) (hd i)
    (hg i) (hg₀ i) (hg₁ i) (ha i) (ha₂ i) hs hsc ?_ ε hε
  intro t ht r s hrs
  rw [map_smul, real_inner_smul_left, real_inner_smul_right]
  by_cases hr : g i r = 0
  · simp [hr]
  by_cases hs' : g i s = 0
  · simp [hs']
  exact (show _ = inner ℝ (v r) (S t (v s)) * (g i r*g i s) by ring).trans_le
    (mul_le_mul_of_nonneg_right (hfar i t ht r s hr hs' hrs) (mul_nonneg (hg₀ i r) (hg₀ i s)))

/-! ## Fourier control along the cone -/

/-- Projection of the scan rectangle onto any ray of the cone. -/
theorem projectedSupport (t s v : ℝ) (ht : |t| ≤ 1/4) (hs : |s| ≤ 1/4)
    (hv : |v| ≤ 1) : |t+v*s| ≤ 1/2 := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h := mul_le_mul hv hs (abs_nonneg _) zero_le_one
  linarith only [h, ht]

/-- The nonzero terms are precisely the odd frequencies. -/
noncomputable def weight (n : ℕ) : ℝ := 4/π^2 * sin (n*π/2) / n^2

private theorem cosineSeries (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun n : ℕ ↦ 1/(n:ℝ)^2 * cos (2*π*n*x)) (π^2*(x^2-x+6⁻¹)) := by
  have hc := hasSum_one_div_nat_pow_mul_cos one_ne_zero hx
  change HasSum (fun n : ℕ ↦ 1/(n:ℝ)^2 * cos (2*π*n*x))
    ((-1:ℝ)^2 * (2*π)^2 / 2 / ↑(Nat.factorial 2) * bernoulliFun 2 x) at hc
  rw [bernoulliFun_two] at hc
  convert hc using 1
  norm_num [Nat.factorial]
  left
  ring

/-- Subtract two Bernoulli cosine expansions to obtain the linear
function on the full support interval, including its endpoints. -/
theorem lineSeries (u : ℝ) (hu : |u| ≤ 1/2) :
    HasSum (fun n : ℕ ↦ weight n * sin (n*π*u)) u := by
  obtain ⟨hl, hr⟩ := abs_le.mp hu
  have hm := cosineSeries (1/4-u/2) (by constructor <;> linarith)
  have hp := cosineSeries (1/4+u/2) (by constructor <;> linarith)
  have h := (hm.sub hp).mul_left (2/π^2)
  have he : 2/π^2 * (π^2*((1/4-u/2)^2-(1/4-u/2)+6⁻¹) -
      π^2*((1/4+u/2)^2-(1/4+u/2)+6⁻¹)) = u := by
    have := Real.pi_ne_zero
    field_simp
    ring
  rw [he] at h
  refine h.congr_fun fun n ↦ ?_
  dsimp only [weight]
  rw [show 2*π*n*(1/4-u/2) = n*π/2-n*π*u by ring,
      show 2*π*n*(1/4+u/2) = n*π/2+n*π*u by ring, cos_sub, cos_add]
  ring

/-- At the right endpoint each summand is the absolute coefficient. -/
theorem weightMass : HasSum (fun n : ℕ ↦ |weight n|) (1/2) := by
  refine (lineSeries (1/2) (by norm_num)).congr_fun fun n ↦ ?_
  have h := sin_nat_mul_pi n
  rw [show n*π = 2*(n*π/2) by ring, sin_two_mul] at h
  have hs : |sin (n*π/2)| = sin (n*π/2)^2 := by
    rcases mul_eq_zero.mp h with ha|hb
    · have h0 := (mul_eq_zero.mp ha).resolve_left (by norm_num)
      simp [h0]
    · have h1 := sin_sq_add_cos_sq (n*π/2)
      rw [hb, zero_pow (by decide : 2 ≠ 0), add_zero] at h1
      rw [h1]
      apply le_antisymm (abs_sin_le_one _)
      exact le_of_sq_le_sq (by rw [sq_abs, h1, one_pow]) (by positivity)
  dsimp only [weight]
  rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4/π^2), abs_of_nonneg
      (by positivity : 0 ≤ (n:ℝ)^2), hs, show n*π*(1/2) = n*π/2 by ring]
  ring

private noncomputable def phasor (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*Complex.I)

private theorem phasorNorm (x : ℝ) : ‖phasor x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

private theorem phasorGap (x y : ℝ) :
    phasor (x+y) - phasor (x-y) = 2*phasor x*Complex.I*(sin y:ℂ) := by
  unfold phasor
  rw [Complex.ofReal_add, Complex.ofReal_sub, add_mul, sub_mul,
    sub_eq_add_neg ((x:ℂ)*Complex.I) ((y:ℂ)*Complex.I),
    Complex.exp_add, Complex.exp_add, ← neg_mul, Complex.exp_mul_I (y:ℂ),
    Complex.exp_mul_I (-(y:ℂ)), Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
  ring

/-- Fourier transform restricted to a ray. The underlying measure is
positive and its integrable density w signed. -/
noncomputable def transform (μ : Measure Ω) (u w : Ω → ℝ) (x : ℝ) : ℂ :=
  ∫ a, phasor (x*u a) * (w a:ℂ) ∂μ

noncomputable def velocity (μ : Measure Ω) (u w : Ω → ℝ) (x : ℝ) : ℂ :=
  ∫ a, phasor (x*u a) * Complex.I * (w a:ℂ) * (u a:ℂ) ∂μ

variable {u w : Ω → ℝ}

private theorem waveIntegrable (hu : Measurable u) (hw : Integrable w μ)
    (x : ℝ) : Integrable (fun a ↦ phasor (x*u a) * (w a:ℂ)) μ := by
  have hc : Continuous phasor := by unfold phasor; fun_prop
  refine (Complex.ofRealCLM.integrable_comp hw).bdd_mul
    (hc.measurable.comp (hu.const_mul x)).aestronglyMeasurable (c := 1) ?_
  exact Eventually.of_forall fun a ↦ (phasorNorm _).le

private theorem zeroFrequency (μ : Measure Ω) (u w : Ω → ℝ) (hw : Integrable w μ) :
    transform μ u w 0 = ((∫ r, w r ∂μ : ℝ) : ℂ) := by
  simp only [transform, phasor, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul]
  exact Complex.ofRealCLM.integral_comp_comm hw

/-- Differentiate the transform of a compactly supported signed test. -/
theorem differentiate (hu : Measurable u) (hw : Integrable w μ)
    (hs : ∀ᵐ a ∂μ, |u a| ≤ 1/2) (x : ℝ) :
    HasDerivAt (transform μ u w) (velocity μ u w x) x := by
  have hc : Continuous phasor := by unfold phasor; fun_prop
  have hm (t : ℝ) : AEStronglyMeasurable
      (fun a ↦ phasor (t*u a)*Complex.I*(w a:ℂ)*(u a:ℂ)) μ :=
    (((hc.measurable.comp (hu.const_mul t)).mul_const Complex.I).aestronglyMeasurable.mul
      (Complex.ofRealCLM.integrable_comp hw).aestronglyMeasurable).mul
      hu.complex_ofReal.aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t a ↦ phasor (t*u a)*(w a:ℂ))
    (F' := fun t a ↦ phasor (t*u a)*Complex.I*(w a:ℂ)*(u a:ℂ))
    (x₀ := x) (s := Set.univ) univ_mem
    (Eventually.of_forall fun t ↦ (waveIntegrable hu hw t).aestronglyMeasurable)
    (waveIntegrable hu hw x) (hm x) ?_ hw.norm ?_).2
  · filter_upwards [hs] with a ha
    intro t _
    rw [norm_mul, norm_mul, norm_mul, phasorNorm, Complex.norm_I, Complex.norm_real,
      Complex.norm_real, one_mul, one_mul, Real.norm_eq_abs (u a)]
    exact mul_le_of_le_one_right (norm_nonneg _) (by linarith)
  · refine Eventually.of_forall fun a t _ ↦ ?_
    have hd := ((((hasDerivAt_id' t).mul_const (u a)).ofReal_comp.mul_const
      Complex.I).cexp).mul_const (w a:ℂ)
    unfold phasor
    convert hd using 1
    rw [one_mul]
    ring

/-- Exchange the sine series and the signed integral. This is the
translation formula used to control the derivative by the transform
itself, even when the transform has strong spatial cancellation. -/
theorem translatedSeries (hu : Measurable u) (hw : Integrable w μ)
    (hs : ∀ᵐ a ∂μ, |u a| ≤ 1/2) (x : ℝ) :
    HasSum (fun n : ℕ ↦ (weight n:ℂ) / 2 *
      (transform μ u w (x+n*π) - transform μ u w (x-n*π))) (velocity μ u w x) := by
  let M a := phasor (x*u a)*Complex.I*(w a:ℂ)
  let R (n : ℕ) (a : Ω) := M a * ((weight n * sin (n*π*u a):ℝ):ℂ)
  have hc : Continuous phasor := by unfold phasor; fun_prop
  have hm : AEStronglyMeasurable M μ :=
    ((hc.measurable.comp (hu.const_mul x)).mul_const Complex.I).aestronglyMeasurable.mul
      (Complex.ofRealCLM.integrable_comp hw).aestronglyMeasurable
  have hr : HasSum (fun n ↦ ∫ a, R n a ∂μ) (velocity μ u w x) := by
    refine hasSum_integral_of_dominated_convergence (F := R) (f := fun a ↦ M a * (u a:ℂ))
      (fun n a ↦ |weight n| * ‖w a‖) ?_ ?_ ?_ ?_ ?_
    · intro n
      have hmeas := ((hu.const_mul (n*π)).sin.const_mul (weight n)).complex_ofReal
      exact hm.mul hmeas.aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun a ↦ ?_
      dsimp only [R, M]
      rw [norm_mul, norm_mul, norm_mul, phasorNorm, Complex.norm_I, Complex.norm_real,
        Complex.norm_real, one_mul, one_mul, Real.norm_eq_abs (weight n * _), abs_mul]
      calc
        _ ≤ ‖w a‖ * (|weight n| * 1) := by gcongr; exact abs_sin_le_one _
        _ = _ := by ring
    · exact Eventually.of_forall fun a ↦ (weightMass.mul_right ‖w a‖).summable
    · have hsum (a : Ω) := (weightMass.mul_right ‖w a‖).tsum_eq
      simp_rw [hsum]
      exact hw.norm.const_mul _
    · exact hs.mono fun a ha ↦ (Complex.hasSum_ofReal.mpr (lineSeries _ ha)).mul_left (M a)
  refine hr.congr_fun fun n ↦ ?_
  unfold transform
  rw [← integral_sub (waveIntegrable hu hw _) (waveIntegrable hu hw _),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
  dsimp only [R, M]
  rw [add_mul, sub_mul, ← sub_mul, phasorGap, Complex.ofReal_mul]
  ring

/-- The subtracted multiplier obeys a pointwise energy estimate along
each ray of the positive-energy cone. -/
theorem subtracted (hu : Measurable u) (hw : Integrable w μ)
    (hs : ∀ᵐ a ∂μ, |u a| ≤ 1/2) {q : ℝ} (hf : ∀ t, ‖transform μ u w t‖ ≤ q)
    {x : ℝ} (hx : 0 ≤ x) :
    ‖transform μ u w x - transform μ u w 0‖^2 ≤ q^2*x := by
  let F := transform μ u w
  have hd (t : ℝ) : ‖velocity μ u w t‖ ≤ q/2 := by
    have hh := translatedSeries hu hw hs t
    rw [show q/2 = 1/2*q by ring]
    refine hh.norm_le_of_bounded (weightMass.mul_right q) fun n ↦ ?_
    have hb : ‖F (t+n*π) - F (t-n*π)‖ ≤ 2*q :=
      (norm_sub_le _ _).trans ((add_le_add (hf _) (hf _)).trans_eq (by ring))
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ |weight n| / 2)).trans_eq
      (by ring)
  have hl : ‖F x - F 0‖ ≤ q/2*x := by
    have hc : Convex ℝ (Set.univ : Set ℝ) := convex_univ
    have h := hc.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (differentiate hu hw hs t).hasDerivWithinAt) (fun t _ ↦ hd t)
      (Set.mem_univ 0) (Set.mem_univ x)
    simpa only [sub_zero, Real.norm_of_nonneg hx] using h
  have hv : ‖F x - F 0‖ ≤ 2*q :=
    (norm_sub_le _ _).trans ((add_le_add (hf _) (hf _)).trans_eq (by ring))
  have h := mul_le_mul hv hl (norm_nonneg _) ((norm_nonneg _).trans hv)
  rw [← sq] at h
  exact h.trans_eq (by ring)

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {energy : X → ℝ}

/-- Integrate the pointwise estimate over the joint spectrum. The
direction of the projected test u may depend on the spectral point. -/
theorem testNorm (v : X → Ω → ℝ) (hv : ∀ p, Measurable (v p)) (hw : Integrable w μ)
    (hs : ∀ p, ∀ᵐ a ∂μ, |v p a| ≤ 1/2) {q : ℝ} (hq : 0 ≤ q)
    (hf : ∀ p t, ‖transform μ (v p) w t‖ ≤ q) (hp : ∀ᵐ p ∂ν, 0 ≤ energy p)
    (hi : Integrable energy ν) {χ : ℝ} (he : (∫ p, energy p ∂ν) ≤ χ) :
    √(∫ p, ‖transform μ (v p) w (energy p) - transform μ (v p) w 0‖^2 ∂ν) ≤ q*√χ := by
  rw [← Real.sqrt_sq hq, ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hi.const_mul (q^2)) ?_) ?_
  · exact hp.mono fun p h ↦ subtracted (hv p) hw (hs p) (hf p) h
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

/-! ## Energy cost of the signed tests -/

/-- Subtract the test mass times the vector at the origin, where the
target vanishes. The spectral norm identity is the joint spectral input. -/
theorem signedSignal [Nonempty X] (v : X → Ω → ℝ)
    (hv : ∀ p, Measurable (v p)) (hw : Integrable w μ)
    (hs : ∀ p, ∀ᵐ a ∂μ, |v p a| ≤ 1/2) {q : ℝ} (hq : 0 ≤ q)
    (hf : ∀ p t, ‖transform μ (v p) w t‖ ≤ q) (hp : ∀ᵐ p ∂ν, 0 ≤ energy p)
    (hi : Integrable energy ν) {χ : ℝ} (he : (∫ p, energy p ∂ν) ≤ χ)
    (a b z : H) (S η J : ℝ) (hj : 0 ≤ J) (hb : ‖b‖ ≤ √J)
    (hbase : |inner ℝ b a| ≤ η) (hsig : S ≤ η + inner ℝ b z)
    (hnorm : ‖z - (∫ r, w r ∂μ) • a‖^2 =
      ∫ p, ‖transform μ (v p) w (energy p) - transform μ (v p) w 0‖^2 ∂ν) :
    S ≤ (1+q)*η + q*√(J*χ) := by
  let c := ∫ r, w r ∂μ
  have hc : |c| ≤ q := by
    obtain ⟨p⟩ := ‹Nonempty X›
    simpa only [zeroFrequency μ _ _ hw, Complex.norm_real, Real.norm_eq_abs, c] using hf p 0
  have hz := testNorm v hv hw hs hq hf hp hi he
  rw [← hnorm, Real.sqrt_sq (norm_nonneg _)] at hz
  have h := (real_inner_le_norm b (z-c • a)).trans
    (mul_le_mul hb hz (norm_nonneg _) (Real.sqrt_nonneg _))
  rw [inner_sub_right, real_inner_smul_right] at h
  have h0 : c * inner ℝ b a ≤ q*η := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul hc hbase (abs_nonneg _) hq
  rw [Real.sqrt_mul hj]
  linarith only [hsig, h, h0]

/-- For the interpolating spatial test the mass is exactly zero,
so subtraction spends none of the calibration budget. -/
theorem zeroMassSignal (v : X → Ω → ℝ)
    (hv : ∀ p, Measurable (v p)) (hw : Integrable w μ) (hzero : (∫ r, w r ∂μ) = 0)
    (hs : ∀ p, ∀ᵐ a ∂μ, |v p a| ≤ 1/2) {q : ℝ} (hq : 0 ≤ q)
    (hf : ∀ p t, ‖transform μ (v p) w t‖ ≤ q) (hp : ∀ᵐ p ∂ν, 0 ≤ energy p)
    (hi : Integrable energy ν) {χ : ℝ} (he : (∫ p, energy p ∂ν) ≤ χ)
    (b z : H) (S η J : ℝ) (hj : 0 ≤ J) (hb : ‖b‖ ≤ √J)
    (hsig : S ≤ η + inner ℝ b z)
    (hnorm : ‖z‖^2 = ∫ p, ‖transform μ (v p) w (energy p)‖^2 ∂ν) :
    S ≤ η + q*√(χ*J) := by
  have hc (p : X) : transform μ (v p) w 0 = 0 := by
    rw [zeroFrequency μ _ _ hw, hzero, Complex.ofReal_zero]
  have hz := testNorm v hv hw hs hq hf hp hi he
  simp_rw [hc, sub_zero, ← hnorm, Real.sqrt_sq (norm_nonneg _)] at hz
  have h := (real_inner_le_norm b z).trans (mul_le_mul hb hz (norm_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_comm χ J, Real.sqrt_mul hj]
  linarith only [hsig, h]

private theorem leakage : 21/(20*cosh 25) ≤ 3/10^11 := by
  have hl : (2718/1000 : ℝ)^25 ≤ exp 25 := by
    rw [show exp 25 = (exp 1)^25 by
      simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 25]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  have hx : 35000000000 < cosh 25 := by
    rw [Real.cosh_eq]
    linarith only [hl, exp_pos (-(25:ℝ))]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hx]

/-- Table I at b = 25 retains the same strict floor after subtraction. -/
theorem tableCost (J χ η : ℝ) (hj : 0 ≤ J) (hχ : 0 ≤ χ) (he : η ≤ 1/10000)
    (h : 1043/10^7 ≤ (1+21/(20*cosh 25))*η + 21/(20*cosh 25)*√(J*χ)) :
    2*10^10 < J*χ := by
  have hq := leakage
  have hb : (1+21/(20*cosh 25))*η ≤ (1+3/10^11)*(1/10000) := by
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans
      (mul_le_mul_of_nonneg_right (add_le_add_right hq _) (by norm_num))
  have hm : 142000 ≤ √(J*χ) := by
    linarith only [h, hb, mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg (J*χ))]
  have hc := pow_le_pow_left₀ (by norm_num) hm 2
  rw [Real.sq_sqrt (mul_nonneg hj hχ)] at hc
  linarith only [hc]

/-- The extra subtraction error fits inside the original exponential
estimate for the compactly restricted Gaussian window. -/
theorem gaussianCost (χ J η : ℝ) (hχ : 0 ≤ χ) (hj : 0 ≤ J)
    (he : 0 < η) (he' : η ≤ 1/4915200)
    (h : ∀ L : ℝ, 256 ≤ L → 1/(3*L) ≤ 640*η + 80*exp (-(L/32)) +
      10*(161*exp (-(L/32)))*(η+√(χ*J))) :
    exp (1/(122880*η)) ≤ χ*J := by
  apply Window.cost η χ J he he' hχ hj
  intro L hL
  unfold Window.test
  have hb := mul_le_mul_of_nonneg_right (by linarith only [he'] : η ≤ 1/2)
    (exp_pos (-(L/32))).le
  linarith only [h L hL, hb, exp_pos (-(L/32))]

/-! ## Central cuts and equal binary vacuum laws -/

omit [InnerProductSpace ℝ H] in
/-- If the energy vanishes, the cone condition kills the spatial
momentum as well. A translated vacuum vector coincides with the original
one under the usual displacement formula for the joint spectral measure. -/
theorem invariant (a b : H) (p : X → ℝ) (t s : ℝ)
    (hcone : ∀ᵐ x ∂ν, |p x| ≤ energy x)
    (hi : Integrable energy ν) (he : (∫ x, energy x ∂ν) ≤ 0)
    (hd : ‖b-a‖^2 = ∫ x, 2-2*cos (t*energy x+s*p x) ∂ν) : b = a := by
  have hp : 0 ≤ᵐ[ν] energy := hcone.mono fun _ hx ↦ (abs_nonneg _).trans hx
  have hz := (integral_eq_zero_iff_of_nonneg_ae hp hi).mp
    (le_antisymm he (integral_nonneg_of_ae hp))
  have hz' : (∫ x, 2-2*cos (t*energy x+s*p x) ∂ν) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hcone, hz] with x hx h0
    change energy x = 0 at h0
    rw [h0] at hx
    have h1 := abs_eq_zero.mp (le_antisymm hx (abs_nonneg _))
    simp [h0, h1]
  rw [hz'] at hd
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hd))

/-- The responses at the two extreme positions force a constant
calibration to lose at least half the target oscillation. -/
theorem centralFloor (c lo hi η δ : ℝ)
    (hlo : |c-lo| ≤ η) (hhi : |c-hi| ≤ η)
    (hs : |lo| ≤ δ) (ht : |hi-7/320| ≤ δ) : 7/640-δ ≤ η := by
  linarith only [(abs_le.mp hlo).2, (abs_le.mp hhi).1,
    (abs_le.mp hs).2, (abs_le.mp ht).1]

/-- The midpoint realizes the minimax error over any bounded range. -/
theorem midpoint (lo hi y : ℝ) (hl : lo ≤ y) (hh : y ≤ hi) :
    |(lo+hi)/2-y| ≤ (hi-lo)/2 := by
  rw [abs_le]
  constructor <;> linarith

/-- The fair projection has zero centered mean. Its signed reflection
scales every squared norm by (c/2)², in particular the vacuum variance
equals the squared range when the gap is c. -/
theorem projectionLaw [CompleteSpace H] (P : H →L[ℝ] H) (o : H) (c : ℝ)
    (hs : IsSelfAdjoint P) (hp : ∀ x, P (P x) = P x) (ho : ‖o‖ = 1)
    (hf : inner ℝ o (P o) = 1/2) :
    inner ℝ o (c • (P o - (1/2:ℝ) • o)) = 0 ∧
    ∀ x, ‖c • (P x - (1/2:ℝ) • x)‖^2 = (c/2)^2 * ‖x‖^2 := by
  constructor
  · rw [real_inner_smul_right, inner_sub_right, hf, real_inner_smul_right,
      real_inner_self_eq_norm_sq, ho]
    ring
  intro x
  have he : ‖P x‖^2 = inner ℝ (P x) x := by
    rw [← real_inner_self_eq_norm_sq, ← P.adjoint_inner_right x (P x),
      hs.adjoint_eq, hp, real_inner_comm]
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_sq_real,
    real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2), he]
  ring

/-- Contribution of the central bit to the fourth-order coefficient. -/
theorem bitCost (s c : ℝ) (hs : 0 < s) :
    Tendsto (fun t : ℝ ↦ 2/s^2 *
      (Population.binary (1/2-t^2*(s*c)/log 2) (1/2) / t^4))
      (𝓝[>] 0) (𝓝 (4*c^2/(log 2)^2)) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have h := (Population.singleLimit (s*c) (p := 1/2) (by norm_num) (by norm_num) hl).const_mul
    (2/s^2)
  convert h using 2
  field_simp
  ring

/-- Combine the central two-position test and the binary-area loss
bound with the exact cone factor and the finite-packet allowances. -/
theorem binaryPacket (B V J η δ q η₀ c lo hi : ℝ)
    (hb : B = log 2/2) (hv : V = B^2) (hj : 0 ≤ J)
    (he : η ≤ 10/10^6) (hd : δ ≤ 32/10^6) (hq : 0 ≤ q) (hcap : q ≤ 16/10^9)
    (hlo : |c-lo| ≤ η₀) (hhi : |c-hi| ≤ η₀) (hs : |lo| ≤ δ) (ht : |hi-7/320| ≤ δ)
    (hscan : 1043/10^7 < η+δ+(B+√(2*V))*q + 21/(20*cosh 25)*√(V*J)) :
    0.0109 < η₀ ∧ η+δ+(B+√(2*V))*q < 42014/10^9 ∧ 3.5*10^13 < J := by
  have hb₀ : 0 < B := by rw [hb]; exact div_pos (log_pos (by norm_num)) (by norm_num)
  have hb₁ : B ≤ 347/1000 := by linarith only [hb, Real.log_two_lt_d9]
  have hC : B+√(2*V) = (1+√2)*B := by
    rw [hv, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_sq hb₀.le, add_mul, one_mul]
  have hsqrt : √2 ≤ 1415/1000 := Real.sqrt_le_iff.mpr (by norm_num)
  have hc : B+√(2*V) ≤ 839/1000 := by
    rw [hC]
    exact (mul_le_mul (add_le_add_right hsqrt 1) hb₁ hb₀.le (by norm_num)).trans (by norm_num)
  have hr := mul_le_mul hc hcap hq (by norm_num)
  refine ⟨BinaryArea.central _ _ (centralFloor c lo hi η₀ δ hlo hhi hs ht) hd,
    by linarith only [he, hd, hr], BinaryArea.binaryLoss J η q hj he hcap ?_⟩
  have hleak := mul_le_mul_of_nonneg_right leakage (Real.sqrt_nonneg (V*J))
  rw [← hb, ← hv, ← hC]
  linarith only [hscan, hd, hleak]

end AreaAlgebra.NestedCuts
