import AreaAlgebra.ChargeExpansion
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Variance after removal of the energy weight

The Legendre integral and the Hankel identification are inputs. Here
we bound the subtracted kernels, justify the bounded pair remainder
and sum the full leading coefficient without a harmonic moment.
-/

open Filter Topology Real AreaAlgebra.StressSeries
namespace AreaAlgebra.VacuumNoise

theorem logKernel {v u : ℝ} (hv : 0 < v) (hu : 0 < u) (hne : v ≠ u) :
    let X := (v^2+u^2)/(2*v*u)
    (1:ℝ)/2 * log ((X+1)/(X-1)) = log ((v+u)/|v-u|) := by
  intro X
  have hn := sub_ne_zero.mpr hne
  have h : X-1 = (v-u)^2/(2*v*u) := by
    unfold X
    field_simp
    ring
  have g : X+1 = (v+u)^2/(2*v*u) := by
    unfold X
    field_simp
    ring
  rw [h, g, show (v+u)^2/(2*v*u)/((v-u)^2/(2*v*u)) = ((v+u)/|v-u|)^2 by
    rw [div_pow, sq_abs]
    field_simp, Real.log_pow]
  norm_num
  ring

theorem width {v u d : ℝ} (hd : 0 < d) (hs : d ≤ 1/2)
    (hv : 1-d ≤ v) (hu : 1-d ≤ u) (hv' : v ≤ 1) (hu' : u ≤ 1)
    (hne : v ≠ u) :
    log (1/d) ≤ log ((v+u)/|v-u|) := by
  apply Real.log_le_log (by positivity)
  have h := abs_pos.mpr (sub_ne_zero.mpr hne)
  rw [div_le_div_iff₀ hd h, one_mul]
  have hw : |v-u| ≤ d := abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith

theorem integrand {X t P : ℝ} (hx : 1 ≤ X) (ht : t < 1) (hp : P ≤ 1) :
    0 ≤ (1-P)/(X-t) ∧ (1-P)/(X-t) ≤ (1-P)/(1-t) :=
  ⟨div_nonneg (by linarith) (by linarith),
   div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)⟩

theorem blockVariable {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    2/(4*u*v/(u+v)^2)-1 = (v^2+u^2)/(2*v*u) := by
  field_simp
  ring

/-- An elementary majorant for the mass times the harmonic number,
which is at most the weight. -/
theorem firstMomentBound (n : ℕ) :
    mass n * weight n ≤ 192 * (1/((n:ℝ)+1)^2) := by
  have hp := positive (weightBound n)
  unfold mass
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_div_iff₀ hp (by positivity), factored]
  unfold weight
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem momentSummable : Summable (fun n ↦ mass n * weight n) := by
  have hs : Summable (fun n : ℕ ↦ 1/((n:ℝ)+1)^2) := by
    have hu := (summable_nat_add_iff 1).2 hasSum_zeta_two.summable
    simpa using hu
  exact Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (massPos n).le (by unfold weight; positivity))
    firstMomentBound (hs.mul_left 192)

/-- A bound uniform over all normalized radial profiles given the
pointwise harmonic comparison for their integrals. -/
theorem pairRemainder {c L : ℝ} {K : ℕ → ℝ}
    (hc : 0 < c) (gap : ∀ n, 0 ≤ L-K n ∧ L-K n ≤ weight n) :
    0 ≤ correction c * L - ∑' n, term c n * K n ∧
    correction c * L - ∑' n, term c n * K n ≤ ∑' n, mass n * weight n := by
  have hn (n : ℕ) : 0 ≤ term c n :=
    (mul_nonneg (by positivity) (massPos n).le).trans (termBounds hc n).1
  have le (n : ℕ) : term c n * (L-K n) ≤ mass n * weight n :=
    mul_le_mul (termBounds hc n).2.le (gap n).2 (gap n).1 (massPos n).le
  have nn (n : ℕ) := mul_nonneg (hn n) (gap n).1
  have hs := Summable.of_nonneg_of_le nn le momentSummable
  have hfull := (series hc).mul_right L
  have hK := hfull.sub hs.hasSum
  simp only [← mul_sub, sub_sub_cancel] at hK
  rw [hK.tsum_eq, sub_sub_cancel]
  exact ⟨tsum_nonneg nn, hs.tsum_le_tsum le momentSummable⟩

/-- Taking the leading logarithm across all weights requires only
summability of the positive masses, even with no rate on the tail. -/
theorem leading {c : ℝ} {μ : ℕ → ℝ} {K : ℕ → ℕ → ℝ}
    (hc : 1 < c) (hm : ∀ j, 0 ≤ μ j) (massSum : HasSum μ (12/(c-1)))
    (perWeight : ∀ j, Tendsto (fun n ↦ K n j) atTop (𝓝 1))
    (major : ∀ᶠ n in atTop, ∀ j, |K n j| ≤ 2) :
    Tendsto (fun n ↦ c^2/36 * ∑' j, μ j * K n j) atTop
      (𝓝 (c^2/(3*(c-1)))) := by
  have h : Tendsto (fun n ↦ ∑' j, μ j * K n j) atTop (𝓝 (∑' j, μ j)) := by
    refine tendsto_tsum_of_dominated_convergence (f := fun n j ↦ μ j * K n j)
      (g := μ) (massSum.summable.mul_right 2) (fun j ↦ ?_) ?_
    · simpa only [mul_one] using (perWeight j).const_mul (μ j)
    · filter_upwards [major] with n hn
      intro j
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hm j)]
      exact mul_le_mul_of_nonneg_left (hn j) (hm j)
  rw [massSum.tsum_eq] at h
  convert h.const_mul (c^2/36) using 2
  have hp := sub_pos.mpr hc
  field_simp
  ring

end AreaAlgebra.VacuumNoise
