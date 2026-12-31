import AreaAlgebra.OrbitAnchor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity

/-!
# Length in the geometric thermal state

The local identification of the state with an exponential change of
coordinates is a conformal net input. We check the resulting chiral
mean, the moment limits on an orbit vector and the leading extensive
term after a radial average. The scale k is 2π divided by the chiral
inverse temperature. The measure μ incorporates the radial weight.
-/

open Filter Topology Real MeasureTheory
open scoped InnerProductSpace

namespace AreaAlgebra.Thermal

noncomputable def kernel (y : ℝ) : ℝ := log (sinh y / y)

theorem chartDerivative (k x : ℝ) :
    HasDerivAt (fun t ↦ exp (k*t)) (k * exp (k*x)) x := by
  simpa [mul_comm] using ((hasDerivAt_id' x).const_mul k).exp

/-- Apply the squared chord of the original orbit formula, with both
endpoint derivatives in the numerator. -/
theorem chiralMean (c k v : ℝ) (hk : 0 < k) (hv : 0 < v) :
    -c/12 * log (OrbitAnchor.ratio (k * exp (k*v)) (k * exp (k*(-v)))
      (exp (k*v)) (exp (k*(-v))) v (-v)) = c/6 * kernel (k*v) := by
  have hy := mul_pos hk hv
  have hs := sinh_pos_iff.mpr hy
  have h : OrbitAnchor.ratio (k * exp (k*v)) (k * exp (k*(-v)))
      (exp (k*v)) (exp (k*(-v))) v (-v) = (sinh (k*v) / (k*v))⁻¹ ^ 2 := by
    have hex : exp (k*v) * exp (-(k*v)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have hd : exp (k*v) - exp (-(k*v)) = 2*sinh (k*v) := by rw [sinh_eq]; ring
    rw [OrbitAnchor.ratio, mul_neg, hd, inv_div]
    field_simp
    rw [mul_comm v k]
    linarith only [hex]
  rw [h, log_pow, log_inv, kernel]
  norm_num
  ring

/-- Affiliation permits the same vector to test the spectral measure.
Strong convergence on it suffices for both moments. -/
theorem moments {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {l : Filter ι} (ψ x : E) (a : ι → E) (ha : Tendsto a l (𝓝 x)) :
    Tendsto (fun i ↦ ⟪ψ, a i⟫_ℂ) l (𝓝 ⟪ψ, x⟫_ℂ) ∧
    Tendsto (fun i ↦ ‖a i‖^2) l (𝓝 (‖x‖^2)) :=
  ⟨tendsto_const_nhds.inner ha, ha.norm.pow 2⟩

theorem factor (y : ℝ) :
    sinh y / y = exp y * (1 - exp (-(2*y))) / (2*y) := by
  rw [mul_sub, mul_one, ← exp_add, show y + -(2*y) = -y by ring, sinh_eq, div_div]

theorem bounds (y : ℝ) (hy : 0 < y) : 0 < kernel y ∧ kernel y ≤ y := by
  have hp := div_pos (sinh_pos_iff.mpr hy) hy
  refine ⟨log_pos ((one_lt_div hy).mpr (self_lt_sinh_iff.mpr hy)), ?_⟩
  rw [kernel, log_le_iff_le_exp hp, factor, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-(2*y))]) (exp_pos y).le

theorem expansion (y : ℝ) (hy : 0 < y) :
    kernel y = y - log (2*y) + log (1 - exp (-(2*y))) := by
  have h : 0 < 1 - exp (-(2*y)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  rw [kernel, factor, log_div (by positivity) (by positivity),
    log_mul (exp_pos y).ne' h.ne', log_exp]
  ring

theorem extensive : Tendsto (fun y : ℝ ↦ kernel y / y) atTop (𝓝 1) := by
  have hid : Tendsto (fun y : ℝ ↦ y) atTop atTop := tendsto_id
  have hf : Tendsto (fun y : ℝ ↦ 2*y) atTop atTop :=
    hid.const_mul_atTop (by norm_num)
  have he := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hf)
  have hr := ((tendsto_const_nhds (x := (1:ℝ))).sub he).log (by simp)
  have hg := ((tendsto_const_nhds (x := (1:ℝ))).sub
    (((tendsto_const_nhds (x := log 2)).div_atTop hid).add
      isLittleO_log_id_atTop.tendsto_div_nhds_zero)).add (hr.div_atTop hid)
  simp only [sub_zero, add_zero] at hg
  refine hg.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  change 1 - (log 2/y + log y/y) + log (1-exp (-(2*y)))/y = kernel y/y
  rw [expansion y hy, log_mul (by norm_num) hy.ne', add_div, sub_div, add_div, div_self hy.ne']

/-- The averaged leading coefficient only needs a positive radius almost
everywhere and a finite first moment. -/
theorem averaged (μ : Measure ℝ) (hp : ∀ᵐ v ∂μ, 0 < v)
    (hi : Integrable (fun v ↦ v) μ) :
    Tendsto (fun k : ℝ ↦ ∫ v, kernel (k*v) / k ∂μ) atTop (𝓝 (∫ v, v ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun v ↦ v) ?_ ?_ hi ?_
  · filter_upwards with k
    unfold kernel
    exact (by fun_prop : Measurable (fun v : ℝ ↦ log (sinh (k*v)/(k*v))/k)).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
    filter_upwards [hp] with v hv
    obtain ⟨h1,h2⟩ := bounds (k*v) (mul_pos hk hv)
    rw [Real.norm_of_nonneg (div_pos h1 hk).le, div_le_iff₀ hk, mul_comm v]
    exact h2
  · filter_upwards [hp] with v hv
    have hid : Tendsto (fun k : ℝ ↦ k) atTop atTop := tendsto_id
    have h := (extensive.comp (hid.atTop_mul_const hv)).mul_const v
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
    change kernel (k*v)/(k*v) * v = kernel (k*v)/k
    field_simp

theorem horizon (G a b r : ℝ) (hr : r = π*(a+b)) :
    π*(3/(2*G))/3 * (a+b) = 2 * (r/(4*G)) := by
  rw [hr]
  ring

end AreaAlgebra.Thermal
