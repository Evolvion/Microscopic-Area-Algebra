import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Momentum tails for the two current constructions

The change of variables, Bessel bound and integrations by parts yield
the pointwise majorant on paper. Here the improper integrals and passage
to the sum over sectors are proved for Lebesgue measure.
-/

open Filter Topology MeasureTheory Set Real
namespace AreaAlgebra.OrbitTail

/-- After weighting the squared error by 1+p, the majorant has mass 1/4. -/
theorem referenceIntegral :
    IntegrableOn (fun p : ℝ ↦ p^3/(1+p)^5) (Ioi 0) ∧
    (∫ p : ℝ in Ioi 0, p^3/(1+p)^5) = 1/4 := by
  let F : ℝ → ℝ := fun p ↦ (p/(1+p))^4/4
  have hd : ∀ p ∈ Ici (0:ℝ), HasDerivAt F (p^3/(1+p)^5) p := by
    intro p hp
    have h : 0 < 1+p := by linarith [mem_Ici.mp hp]
    have h₁ := hasDerivAt_id' p
    have h₂ := (hasDerivAt_const p (1:ℝ)).add h₁
    convert (((h₁.div h₂ h.ne').pow 4).div_const 4) using 1
    norm_num
    field_simp
  have hn : ∀ p ∈ Ioi (0:ℝ), 0 ≤ p^3/(1+p)^5 := by
    intro p hp
    have := mem_Ioi.mp hp
    positivity
  have ht : Tendsto (fun p : ℝ ↦ 1+p) atTop atTop :=
    tendsto_atTop_mono (fun p ↦ le_add_of_nonneg_left zero_le_one) tendsto_id
  have hq : Tendsto (fun p : ℝ ↦ p/(1+p)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_inv_atTop_zero.comp ht)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with p hp
    change 1 - (1+p)⁻¹ = p/(1+p)
    field_simp
    ring
  have lim : Tendsto F atTop (𝓝 (1/4)) := by
    simpa only [one_pow] using (hq.pow 4).div_const 4
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn lim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hn lim]
  simp [F]

/-- A pointwise bound on a reference component controls its squared
graph norm. Both integrability and the numerical estimate are conclusions. -/
theorem component {r : ℝ → ℂ} {b : ℝ}
    (meas : AEStronglyMeasurable (fun p ↦ (1+p)*‖r p‖^2) (volume.restrict (Ioi 0)))
    (major : ∀ p > 0, ‖r p‖^2 ≤ b * p^3/(1+p)^6) :
    IntegrableOn (fun p ↦ (1+p)*‖r p‖^2) (Ioi 0) ∧
    (∫ p in Ioi 0, (1+p)*‖r p‖^2) ≤ b/4 := by
  have hp := ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))
  have hn : ∀ᵐ p ∂volume.restrict (Ioi 0), 0 ≤ (1+p)*‖r p‖^2 := by
    filter_upwards [hp] with p h
    have := mem_Ioi.mp h
    positivity
  have hb : ∀ᵐ p ∂volume.restrict (Ioi 0), (1+p)*‖r p‖^2 ≤ b*(p^3/(1+p)^5) := by
    filter_upwards [hp] with p h
    have ht := mem_Ioi.mp h
    refine (mul_le_mul_of_nonneg_left (major p ht) (by positivity : 0 ≤ 1+p)).trans ?_
    apply le_of_eq
    field_simp
  have hi := referenceIntegral.1.integrable.const_mul b
  have hr := hi.mono_nonneg meas hn hb
  refine ⟨hr, (integral_mono_ae hr hi hb).trans ?_⟩
  rw [integral_const_mul, referenceIntegral.2]
  exact le_of_eq (by ring)

/-- Sectorwise graph estimates with the same scale constant are summable
without any weight moment beyond the total mass. -/
theorem sectors {ι : Type*} {m d : ι → ℝ} (A e : ℝ)
    (mass : Summable m) (pos : ∀ i, 0 ≤ d i)
    (bound : ∀ i, d i ≤ A^2*e^4*m i/4) :
    Summable d ∧ ∑' i, d i ≤ A^2*e^4*(∑' i, m i)/4 := by
  have h : ∀ i, d i ≤ (A^2*e^4/4)*m i := by
    intro i
    exact (bound i).trans (le_of_eq (by ring))
  have hi := mass.mul_left (A^2*e^4/4)
  have hg := hi.of_nonneg_of_le pos h
  refine ⟨hg, (hg.tsum_le_tsum h hi).trans ?_⟩
  rw [mass.tsum_mul_left]
  exact le_of_eq (by ring)

/-- At unit charge Plancherel gives three regions separated by 1 and R.
Evaluate the two finite pieces and the improper tail. -/
theorem unitCharge (R : ℝ) (hR : 1 ≤ R) :
    (∫ q : ℝ in (0:ℝ)..1, q/R) + (∫ q : ℝ in (1:ℝ)..R, (1/q)/R) +
    (∫ q : ℝ in Ioi R, 1/q^2) = (3/2 + log R)/R := by
  have hp : 0 < R := by linarith
  have hd : ∀ p ∈ Ici R, HasDerivAt (fun q : ℝ ↦ -q⁻¹) (1/p^2) p := by
    intro p h
    have hx := hp.trans_le (mem_Ici.mp h)
    rw [one_div, ← neg_neg ((p^2)⁻¹)]
    exact (hasDerivAt_inv hx.ne').neg
  have hn : ∀ p ∈ Ioi R, 0 ≤ 1/p^2 := by intros; positivity
  have lim : Tendsto (fun q : ℝ ↦ -q⁻¹) atTop (𝓝 0) := by
    simpa only [neg_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  rw [intervalIntegral.integral_div, intervalIntegral.integral_div,
    integral_id, integral_one_div_of_pos zero_lt_one hp, div_one,
    integral_Ioi_of_hasDerivAt_of_nonneg' hd hn lim]
  ring

end AreaAlgebra.OrbitTail
