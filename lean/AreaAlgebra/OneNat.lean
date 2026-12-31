import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One nat of coherent output

The signed signal, variance estimate, odd and even block trace norms,
and recovery inequality come from the paper. The exponential comparison
works for any probability law on a bounded interval.
-/

open Real MeasureTheory

namespace AreaAlgebra.OneNat

/-- Odd trace and even rank-two trace norm after sign averaging. -/
theorem mixture (n : ℝ) (hn : 0 ≤ n) :
    let p := (1-exp (-(2*n)))/2
    p + √(p^2+2*(1-exp (-n))^2) ≤ (1+√3)*n := by
  let p := (1-exp (-(2*n)))/2
  have hp : 0 ≤ p := by
    unfold p
    linarith [exp_le_one_iff.mpr (by linarith : -(2*n) ≤ 0)]
  have hs : p ≤ n := by unfold p; linarith [add_one_le_exp (-(2*n))]
  have ht : 1-exp (-n) ≤ n := by linarith [add_one_le_exp (-n)]
  have ht' : 0 ≤ 1 - exp (-n) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have hr : √(p^2+2*(1-exp (-n))^2) ≤ √3*n := by
    apply (sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt (by norm_num)]
    linarith only [pow_le_pow_left₀ hp hs 2, pow_le_pow_left₀ ht' ht 2]
  change p+_ ≤ _
  linarith only [hs,hr]

theorem tail (x : ℝ) : HasSum (fun n : ℕ ↦ x^(n+2) / ((n+2).factorial : ℝ))
    (exp x - (1+x)) := by
  have h := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ x^n/(n.factorial:ℝ)) 2).mpr
    (NormedSpace.expSeries_div_hasSum_exp x)
  simpa [Real.exp_eq_exp_ℝ, Finset.sum_range_succ] using h

/-- Scalar Bennett bound for an observable in the unit ball. -/
theorem pointwise (u x : ℝ) (hu : 0 ≤ u) (hx : |x| ≤ 1) :
    exp (u*x) ≤ 1+u*x + (exp u-1-u)*x^2 := by
  have h : exp (u*x) - (1+u*x) ≤ (exp u - (1+u))*x^2 := by
    refine hasSum_le ?_ (tail (u*x)) ((tail u).mul_right _)
    intro n
    rw [mul_pow, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [pow_add]
    exact mul_le_of_le_one_left (sq_nonneg _)
      ((le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx))
  linarith only [h]

/-- Integrate against the vacuum spectral law. -/
theorem vacuum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : Ω → ℝ) (u q : ℝ) (hu : 0 ≤ u)
    (hy : ∀ᵐ w ∂μ, |Y w| ≤ 1) (hi : Integrable Y μ)
    (hs : Integrable (fun w ↦ Y w ^ 2) μ)
    (he : Integrable (fun w ↦ exp (u*Y w)) μ)
    (hz : ∫ w, Y w ∂μ = 0) (hv : (∫ w, Y w ^ 2 ∂μ) ≤ q^2) :
    (∫ w, exp (u*Y w) ∂μ) ≤ 1 + (exp u-1-u)*q^2 := by
  have ha : Integrable (fun w ↦ 1+u*Y w) μ := (integrable_const (1:ℝ) (μ := μ)).add (hi.const_mul u)
  have hc := hs.const_mul (exp u-1-u)
  have h := integral_mono_ae he (ha.add hc) (hy.mono fun w h ↦ pointwise u _ hu h)
  simp only [Pi.add_apply] at h
  rw [integral_add ha hc, integral_add (integrable_const _) (hi.const_mul u),
    integral_const, integral_const_mul, integral_const_mul, hz] at h
  have ht := mul_le_mul_of_nonneg_left hv
    (by linarith [add_one_le_exp u] : 0 ≤ exp u-1-u)
  simpa using h.trans (add_le_add_right ht _)

/-- The order-nine test gives a strict bound with conservative constants. -/
theorem nine : 8000 < exp 9 ∧ exp 9 < 8200 ∧ 4000 < cosh 9 := by
  have h : exp 9 = exp 1 ^ 9 := by
    rw [← exp_nat_mul]
    norm_num
  have ha : 8000 < exp 9 := by
    rw [h]
    exact lt_trans (by norm_num : (8000:ℝ) < 2.718^9)
      (pow_lt_pow_left₀ (by linarith [exp_one_gt_d9] : (2.718:ℝ) < exp 1)
        (by norm_num) (by decide))
  refine ⟨ha,?_,?_⟩
  · rw [h]
    exact lt_trans (pow_lt_pow_left₀ (by linarith [exp_one_lt_d9] : exp 1 < 2.719)
      (exp_pos _).le (by decide : 9 ≠ 0)) (by norm_num)
  · rw [cosh_eq]
    linarith only [ha,exp_pos (-9)]

/-- Use the midpoint estimate for two normalized states on exp(9Y).
The coherent displacement, target signal and recovery are external. -/
theorem loss (D q m v w Δ : ℝ) (hd : 0 ≤ D)
    (hd' : D ≤ (1+√3)*(16/10^9)) (hq : 0 ≤ q) (hq' : q ≤ 21/(20*cosh 9))
    (hm : (363.2-10-32)/10^6/0.347 ≤ m)
    (hv : v ≤ 1 + (exp 9-1-9)*q^2)
    (hw : 0 < w) (hclose : w - v ≤ (exp 9-exp (-9))*D/2)
    (hrec : 9*m-log w ≤ Δ) : 0.0075 < Δ := by
  obtain ⟨hl,hu,hc⟩ := nine
  have he : √3 < 1.75 := (sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hdt : D ≤ 4.4/10^8 := by linarith only [he,hd']
  have hqt : q ≤ 21/(20*4000) :=
    hq'.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (mul_le_mul_of_nonneg_left hc.le (by norm_num)))
  have ht := mul_le_mul (by linarith only [hu] : exp 9-1-9 ≤ 8200)
    (pow_le_pow_left₀ hq hqt 2) (sq_nonneg _) (by norm_num)
  have ht' := mul_le_mul (by linarith only [hu,exp_pos (-9)] : exp 9-exp (-9) ≤ 8200)
    hdt hd (by norm_num)
  linarith only [ht,ht',hclose,hrec,hv,hm,log_le_sub_one_of_pos hw]

end AreaAlgebra.OneNat
