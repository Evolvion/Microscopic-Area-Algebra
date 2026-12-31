import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radial resolution of an interval length

On the positive half-line write the radius density as w(v) = v j(v).
For a smooth interior density j is continuous across zero. This file
checks the radial integral transform, its exact norm, the response at
one endpoint, the constrained infimum in energy space and the finite-time
commutator estimate for overlapping radial weights. The
stress correlation function, identification of the Hilbert vectors
and construction of bounded local approximants are analytic inputs.
-/

open Filter MeasureTheory Real Set Topology

namespace AreaAlgebra.Geodesic

noncomputable def tail (j : ℝ → ℝ) (x : ℝ) := ∫ v in x..1, j v

noncomputable def lapse (j : ℝ → ℝ) (x : ℝ) :=
  (tail (fun v ↦ v^2 * j v) x - x^2 * tail j x) / 2

theorem tailDerivative {j : ℝ → ℝ} (hj : Continuous j) (x : ℝ) :
    HasDerivAt (tail j) (-j x) x :=
  intervalIntegral.integral_hasDerivAt_left (hj.intervalIntegrable x 1)
    hj.stronglyMeasurable.stronglyMeasurableAtFilter hj.continuousAt

theorem lapseDerivative {j : ℝ → ℝ} (hj : Continuous j) (x : ℝ) :
    HasDerivAt (lapse j) (-(x * tail j x)) x := by
  have hd := tailDerivative ((continuous_id.pow 2).mul hj) x
  have he := ((hasDerivAt_id' x).pow 2).fun_mul (tailDerivative hj x)
  convert (hd.sub he).div_const 2 using 1
  · rfl
  · dsimp
    ring

theorem secondDerivative {j : ℝ → ℝ} (hj : Continuous j) (x : ℝ) :
    HasDerivAt (fun v ↦ -(v * tail j v)) (x * j x - tail j x) x := by
  convert ((hasDerivAt_id' x).fun_mul (tailDerivative hj x)).neg using 1
  ring

/-- The response at the sharp radius v for the pulse equal to the
derivative of the averaged lapse, in units of the two chiral factors. -/
theorem pointResponse (j : ℝ → ℝ) {v : ℝ} (hv : 0 < v) :
    2 * (v*j v - tail j v) - 2 * (-(v*tail j v))/v = 2 * (v*j v) := by
  field_simp
  ring

/-- The defect in the square is exactly the derivative of x W(x)^2. -/
theorem defectDerivative {j : ℝ → ℝ} (hj : Continuous j) (x : ℝ) :
    HasDerivAt (fun v ↦ v * tail j v ^ 2)
      ((x * j x - tail j x)^2 - (x * j x)^2) x := by
  convert (hasDerivAt_id' x).fun_mul ((tailDerivative hj x).pow 2) using 1
  simp only [Pi.pow_apply]
  ring

theorem radialIsometry {j : ℝ → ℝ} (hj : Continuous j) :
    (∫ x in (0:ℝ)..1, (x * j x - tail j x)^2) =
    ∫ x in (0:ℝ)..1, (x * j x)^2 := by
  have hW : Continuous (tail j) := continuous_iff_continuousAt.mpr fun x ↦
    (tailDerivative hj x).continuousAt
  have hx : Continuous (fun x ↦ x*j x) := continuous_id.mul hj
  have hl := (((hx.sub hW).pow 2).intervalIntegrable 0 1 (μ := volume))
  have hr := ((hx.pow 2).intervalIntegrable 0 1 (μ := volume))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ defectDerivative hj x) (hl.sub hr)
  change IntervalIntegrable (fun x ↦ (x * j x - tail j x)^2) volume 0 1 at hl
  change IntervalIntegrable (fun x ↦ (x * j x)^2) volume 0 1 at hr
  rw [intervalIntegral.integral_sub hl hr] at he
  simpa [tail, sub_eq_zero] using he

/-- The normalized flat density minimizes squared norm at fixed width.
The proof subtracts the mean before integrating. -/
theorem width {w : ℝ → ℝ} (hw : Continuous w) {a b : ℝ} (h : a < b)
    (hu : (∫ x in a..b, w x) = 1) :
    1/(b-a) ≤ ∫ x in a..b, w x ^ 2 := by
  let c := 1/(b-a)
  have hc : (b-a)*c = 1 := by
    unfold c
    field_simp [sub_ne_zero.mpr h.ne']
  have hi := intervalIntegral.integral_nonneg (μ := volume) (f := fun x ↦
      (w x ^ 2 - 2*c*w x) + c^2) h.le
      (fun x _ ↦ by nlinarith only [sq_nonneg (w x - c)])
  have h₁ := (hw.pow 2).intervalIntegrable a b (μ := volume)
  have h₂ := (continuous_const.mul hw : Continuous (fun x ↦ 2*c*w x)).intervalIntegrable
    a b (μ := volume)
  change IntervalIntegrable (fun x ↦ w x ^ 2) volume a b at h₁
  change IntervalIntegrable (fun x ↦ 2*c*w x) volume a b at h₂
  have h₃ : IntervalIntegrable (fun x ↦ w x ^ 2 - 2*c*w x) volume a b := h₁.sub h₂
  rw [intervalIntegral.integral_add h₃ intervalIntegrable_const,
    intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_const_mul,
    hu, intervalIntegral.integral_const, smul_eq_mul] at hi
  change c ≤ _
  linarith only [hi, congrArg (fun y : ℝ ↦ y * c) hc]

section Energy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- q is the target energy vector. The available pulses contain q.
Every pulse z acts by twice its real inner product with the vector. -/
def Calibrated (P : Set H) (q a : H) (e : ℝ) : Prop :=
  ∀ z ∈ P, |inner ℝ z (a-q)| ≤ e*‖z‖*‖q‖

theorem singlePulse {q a : H} {e χ : ℝ} (he : e ≤ 1) (hq : q ≠ 0)
    (hp : |inner ℝ q (a-q)| ≤ e*‖q‖*‖q‖) (hχ : ‖a‖^2 ≤ χ) :
    (1-e)^2 * ‖q‖^2 ≤ χ := by
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at hp
  have ha : (1-e) * ‖q‖ ≤ ‖a‖ := by
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hq)
    linarith only [(abs_le.mp hp).1, real_inner_le_norm q a]
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr he) (norm_nonneg q)) ha 2).trans hχ

theorem allPulses {P : Set H} {q a : H} {e : ℝ} (ha : ‖a-q‖ ≤ e*‖q‖) :
    Calibrated P q a e := by
  intro z _
  apply (abs_real_inner_le_norm z (a-q)).trans
  exact (mul_le_mul_of_nonneg_left ha (norm_nonneg z)).trans_eq (by ring)

/-- Realizable pairs are (energy vector, slope). All realizations satisfy
the nested energy inequality. Local approximants and their scalar multiples
have continuous energy vectors in radius, so their slopes are exact. -/
theorem price {P : Set H} {q : H} {e : ℝ} (positive : 0 < e) (small : e < 1)
    (hq : q ≠ 0) (available : q ∈ P) (realized : H → ℝ → Prop)
    (bound : ∀ a χ, realized a χ → ‖a‖^2 ≤ χ)
    (x : ℕ → H) (limit : Tendsto x atTop (𝓝 q))
    (localization : ∀ n : ℕ, ∀ β : ℝ, 0 < β → β < 1 →
      realized (β • x n) (‖β • x n‖^2)) :
    IsGLB {χ | ∃ a : H, realized a χ ∧ Calibrated P q a e} ((1-e)^2 * ‖q‖^2) := by
  constructor
  · rintro χ ⟨a,hs,hc⟩
    exact singlePulse small.le hq (hc q available) (bound a χ hs)
  intro l hl
  have trial (β : ℝ) (hβ : 1-e < β) (hb : β < 1) : l ≤ β^2 * ‖q‖^2 := by
    have hpos := (sub_pos.mpr small).trans hβ
    have ht := limit.const_smul β
    have hlim : ‖β • q - q‖ < e * ‖q‖ := by
      have hs : (β-1) • q = β • q - q := by rw [sub_smul, one_smul]
      rw [← hs, norm_smul, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hb)]
      exact mul_lt_mul_of_pos_right (by linarith only [hβ]) (norm_pos_iff.mpr hq)
    rw [← mul_pow, ← Real.norm_of_nonneg hpos.le, ← norm_smul]
    apply ge_of_tendsto (ht.norm.pow 2)
    filter_upwards [((ht.sub_const q).norm).eventually_lt_const hlim] with n hn
    exact hl ⟨_,localization n β hpos hb, allPulses hn.le⟩
  have hc : Continuous (fun β : ℝ ↦ β^2*‖q‖^2) :=
    (continuous_id.pow 2).mul continuous_const
  apply ge_of_tendsto (hc.continuousWithinAt (x := 1-e) (s := Ioi (1-e)))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 1-e < 1 by linarith))] with β hβ hb
  exact trial β hβ hb

end Energy

/-- The two-profile version of the defect, also valid for disjoint supports. -/
theorem overlapDerivative {j k : ℝ → ℝ} (hj : Continuous j) (hk : Continuous k) (x : ℝ) :
    HasDerivAt (fun v ↦ v * tail j v * tail k v)
      ((x * j x - tail j x) * (x * k x - tail k x) - (x * j x) * (x * k x)) x := by
  convert ((hasDerivAt_id' x).fun_mul (tailDerivative hj x)).fun_mul
    (tailDerivative hk x) using 1
  ring

theorem overlap {j k : ℝ → ℝ} (hj : Continuous j) (hk : Continuous k) :
    (∫ x in (0:ℝ)..1, (x * j x - tail j x) * (x * k x - tail k x)) =
    ∫ x in (0:ℝ)..1, (x * j x) * (x * k x) := by
  have hj' : Continuous (tail j) := continuous_iff_continuousAt.mpr fun x ↦
    (tailDerivative hj x).continuousAt
  have hk' : Continuous (tail k) := continuous_iff_continuousAt.mpr fun x ↦
    (tailDerivative hk x).continuousAt
  have hx : Continuous (fun x ↦ x*j x) := continuous_id.mul hj
  have hy : Continuous (fun x ↦ x*k x) := continuous_id.mul hk
  have hl := ((hx.sub hj').mul (hy.sub hk')).intervalIntegrable 0 1 (μ := volume)
  have hr := (hx.mul hy).intervalIntegrable 0 1 (μ := volume)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ overlapDerivative hj hk x) (hl.sub hr)
  change IntervalIntegrable (fun x ↦ (x*j x-tail j x)*(x*k x-tail k x)) volume 0 1 at hl
  change IntervalIntegrable (fun x ↦ (x*j x)*(x*k x)) volume 0 1 at hr
  rw [intervalIntegral.integral_sub hl hr] at he
  simpa [tail, sub_eq_zero] using he

/-- Bound the error of linearizing a cross spectral integral by two
nonnegative third moments. A and B are their positive square roots. -/
theorem sineMajorant {t A B : ℝ} (ht : 0 ≤ t) (ha : 0 < A) (hb : 0 < B)
    (p f g : ℝ) :
    |Real.sin (t*p) * (f*g) - t * (p*(f*g))| ≤
      t^3/(12*A*B) * (B^2 * (|p|^3*f^2) + A^2 * (|p|^3*g^2)) := by
  have h : 2*A*B*|f*g| ≤ B^2*f^2 + A^2*g^2 := by
    rw [abs_mul]
    have hu := sq_nonneg (B*|f| - A*|g|)
    nlinarith only [hu, show (B*|f|)^2 = B^2*f^2 by rw [mul_pow, sq_abs],
      show (A*|g|)^2 = A^2*g^2 by rw [mul_pow, sq_abs]]
  calc
    _ = |t*p - Real.sin (t*p)| * |f*g| := by
      rw [← abs_mul, sub_mul, abs_sub_comm]
      ring_nf
    _ ≤ |t*p|^3/6 * |f*g| :=
      mul_le_mul_of_nonneg_right (Real.abs_sub_sin_le _) (abs_nonneg _)
    _ = t^3/(12*A*B) * |p|^3 * (2*A*B*|f*g|) := by
      rw [abs_mul, abs_of_nonneg ht, mul_pow]
      field_simp
      ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left h (show 0 ≤ t^3/(12*A*B)*|p|^3 by positivity)).trans_eq
      ring

/-- For real spectral amplitudes the imaginary part of the vacuum pairing
is the sine transform. The commutator estimate holds at finite time. -/
theorem finiteTime {μ : Measure ℝ} {f g : ℝ → ℝ} {t A B : ℝ}
    (ht : 0 ≤ t) (ha : 0 < A) (hb : 0 < B)
    (hf : Integrable (fun p ↦ |p|^3 * f p ^ 2) μ)
    (hg : Integrable (fun p ↦ |p|^3 * g p ^ 2) μ)
    (hi : Integrable (fun p ↦ Real.sin (t*p) * (f p * g p)) μ)
    (hj : Integrable (fun p ↦ p * (f p * g p)) μ)
    (hA : (∫ p, |p|^3 * f p ^ 2 ∂μ) = A^2)
    (hB : (∫ p, |p|^3 * g p ^ 2 ∂μ) = B^2) :
    |(∫ p, Real.sin (t*p) * (f p * g p) ∂μ) - t * (∫ p, p * (f p * g p) ∂μ)| ≤
      t^3*A*B/6 := by
  rw [← integral_const_mul, ← integral_sub hi (hj.const_mul t), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h₁ := hf.const_mul (B^2)
  have h₂ := hg.const_mul (A^2)
  apply (integral_mono (hi.sub (hj.const_mul t)).norm
    ((h₁.add h₂).const_mul (t^3/(12*A*B))) ?_).trans_eq
  · simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add h₁ h₂, integral_const_mul, integral_const_mul, hA, hB]
    field_simp
    ring
  · intro p
    simp only [Pi.sub_apply, Pi.add_apply, Real.norm_eq_abs]
    exact sineMajorant ht ha hb p (f p) (g p)

/-- Strict positivity at a fixed pair survives vacuum convergence of
the clipped commutators. Both signs of time remain strictly nested. -/
theorem fixedPair {r s t K A B C : ℝ} {clip : ℕ → ℝ}
    (ht : 0 < t) (hgap : t < |r-s|) (hpos : t^2*A*B < 6*K)
    (he : |C-t*K| ≤ t^3*A*B/6) (hclip : Tendsto clip atTop (𝓝 C)) :
    0 < C ∧ ∀ᶠ n in atTop, 0 < clip n ∧ |t| < |r-s| := by
  have hp : 0 < C := by
    linarith only [(abs_le.mp he).1, mul_lt_mul_of_pos_left hpos ht]
  refine ⟨hp, ?_⟩
  filter_upwards [hclip.eventually (lt_mem_nhds hp)] with n hn
  exact ⟨hn, by rwa [abs_of_pos ht]⟩

/-- The example in units of πc/3, using the three polynomial moment
bounds. A lower threshold of 3/20 in these units means πc/20. -/
theorem exampleCuts {K A B C : ℝ} {clip : ℕ → ℝ}
    (hk : 10/3 < K) (ha : A^2 < 510) (hb : B^2 < 700)
    (he : |C-(1/20)*K| ≤ (1/20)^3*A*B/6) (hclip : Tendsto clip atTop (𝓝 C)) :
    1/20 < |(1:ℝ)-9/10| ∧ 37/240 < C ∧ ∀ᶠ n in atTop, 3/20 < clip n := by
  have hp : A*B < 600 := by
    have hu := mul_le_mul ha.le hb.le (sq_nonneg B) (by norm_num)
    nlinarith only [hu, sq_nonneg (A*B-600)]
  have hc : 37/240 < C := by linarith only [hk, hp, (abs_le.mp he).1]
  exact ⟨by norm_num, hc, hclip.eventually (lt_mem_nhds (by linarith only [hc]))⟩

end AreaAlgebra.Geodesic
