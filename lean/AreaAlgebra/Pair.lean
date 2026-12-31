import AreaAlgebra.Population
import Mathlib.Analysis.Real.Sqrt

/-!
A concrete positive area on two independent identical Bernoulli registers.
The input r or s is the occupation, either zero or one. A is normalized
by four Planck areas and k is the multiplier of the quartic correction.
-/

open Filter Topology
namespace AreaAlgebra.Pair

noncomputable def area (w k g p r s : ℝ) : ℝ :=
  w + g*(r-p) + g*(s-p) - k*(r-p)*(s-p)/(p*(1-p))

/-- The actual four outcome probabilities for two independent bits. -/
noncomputable def mean (q : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  (1-q)^2*f 0 0 + q*(1-q)*(f 0 1 + f 1 0) + q^2*f 1 1

/-- Sufficient positivity threshold for all four outcomes (even for
occupations in the full unit square). The thermal branch has p ≤ 1/2. -/
theorem positive {w k g p r s : ℝ} (hp : 0 < p) (hhalf : p ≤ 1/2)
    (hg : 0 ≤ g) (hk : 0 ≤ k) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hw : 2*g*p + k*(1-p)/p < w) :
    0 < area w k g p r s := by
  have hp1 : 0 < 1-p := by linarith
  have hr' : |r-p| ≤ 1-p := abs_le.mpr ⟨by linarith, by linarith⟩
  have hs' : |s-p| ≤ 1-p := abs_le.mpr ⟨by linarith, by linarith⟩
  have hu : (r-p)*(s-p) ≤ (1-p)*(1-p) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hr' hs' (abs_nonneg _) hp1.le
  have hx : k*(r-p)*(s-p)/(p*(1-p)) ≤ k*(1-p)/p := by
    rw [mul_assoc k (r-p)]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu hk)
      (mul_pos hp hp1).le).trans (le_of_eq ?_)
    field_simp
  unfold area
  linarith [mul_nonneg hg hr, mul_nonneg hg hs]

/-- At fixed w > k the positivity threshold is met for small gaps. -/
theorem smallGap {w k : ℝ} (hw : k < w) :
    ∀ᶠ g : ℝ in 𝓝[>] 0,
      2*g*(1/(1+Real.exp g)) +
        k*(1-1/(1+Real.exp g))/(1/(1+Real.exp g)) < w := by
  have hh : Tendsto (fun g : ℝ ↦ 2*g*(1/(1+Real.exp g)) +
      k*(1-1/(1+Real.exp g))/(1/(1+Real.exp g))) (𝓝[>] 0) (𝓝 k) := by
    let f := fun g : ℝ ↦ 2*g*(1/(1+Real.exp g)) +
      k*(1-1/(1+Real.exp g))/(1/(1+Real.exp g))
    have hc : ContinuousAt f 0 := by
      unfold f
      fun_prop (disch := positivity)
    have he : f 0 = k := by unfold f; rw [Real.exp_zero]; ring
    have hc' : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := tendsto_nhdsWithin_of_tendsto_nhds hc
    rw [he] at hc'
    exact hc'
  exact hh.eventually_lt_const hw

theorem expectation (w k g p q : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    mean q (area w k g p) =
      w + 2*g*(q-p) - k*(q-p)^2/(p*(1-p)) := by
  have := sub_pos.mpr hp1
  unfold mean area
  field_simp
  ring

theorem referenceMean (w k g p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    mean p (area w k g p) = w := by
  rw [expectation _ _ _ _ _ hp hp1]
  ring

/-- The independent pair costs k² in additional vacuum variance. -/
theorem variance (w k g p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    mean p (fun r s ↦ (area w k g p r s - w)^2) =
      2*(g^2*p*(1-p)) + k^2 := by
  have := sub_pos.mpr hp1
  unfold mean area
  field_simp
  ring

/-- The correction is exactly quartic in the amplitude, with no truncation. -/
theorem response (w k g p d t : ℝ) (hp : 0 < p) (hp1 : p < 1) (hg : 0 < g) :
    mean (p-t^2*d/(2*g)) (area w k g p) =
      w - t^2*d - k*t^4*d^2/(4*(g^2*p*(1-p))) := by
  rw [expectation _ _ _ _ _ hp hp1]
  have := sub_pos.mpr hp1
  field_simp
  ring

/-- The repaired positive readout can pay the strictly positive entropy
cost on every sufficiently small nonzero signal with d ≠ 0. -/
theorem repaired {w k g p d : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hg : 0 < g) (hd : d ≠ 0) (hk : 1 < k) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      t^2*d + 2*Population.binary (p-t^2*d/(2*g)) p <
        w - mean (p-t^2*d/(2*g)) (area w k g p) := by
  have hpos : 0 < d^2/(4*(g^2*p*(1-p))) := by
    have := sub_pos.mpr hp1
    positivity
  have he := (Population.pairLimit d hp hp1 hg).eventually_lt_const
    (lt_mul_of_one_lt_left hpos hk)
  filter_upwards [eventually_mem_nhdsWithin, he] with t ht he'
  change 0 < t at ht
  rw [response w k g p d t hp hp1 hg]
  have hb := (div_lt_iff₀ (pow_pos ht 4)).mp he'
  rw [show k*t^4*d^2/(4*(g^2*p*(1-p))) = k*(d^2/(4*(g^2*p*(1-p))))*t^4 by ring]
  linarith only [hb]

end AreaAlgebra.Pair
