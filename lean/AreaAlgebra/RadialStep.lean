import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The local sign calculation in the backward triangular solve for annular tests.
Here g and h are successive scaled unknowns. Clearing denominators
avoids any conventions about a vanishing first radial endpoint.
-/

open Finset
namespace AreaAlgebra.RadialStep

/-- Two consecutive row differences force the scaled solution to decrease.
U = 1 + S₁ and V = 1 - S₂ describe the common tail. -/
theorem backward (a b c g h U V : ℝ)
    (ha : 0 ≤ a) (hab : a < b) (hbc : b < c)
    (hh : 0 < h) (tail : 0 < U + b*c*V)
    (row₁ : (b+c)*h = c^2 * (2*U - (b^2+c^2)*V))
    (row₂ : c^2*(a+b)*g = b^2*c^2 * (2*U - (a^2+b^2)*V)
              + (c-b)*h*(2*b*c+a^2+b^2)) :
    h < g := by
  have hb : 0 < b := ha.trans_lt hab
  have hc : 0 < c := hb.trans hbc
  have hd : 0 < c^2 - a^2 := by nlinarith [hab.trans hbc]
  have eq : c^2 * (a+b) * (b+c)^2 * (g-h) =
      c^2 * ((b-a)*(c-a)*(b+c)*h + 2*b^2*(c^2-a^2)*(U+b*c*V)) := by
    linear_combination (b+c)^2 * row₂ - b^2*(a^2+b^2+2*b*c) * row₁
  have h₁ : 0 < b-a := sub_pos.mpr hab
  have h₂ : 0 < c-a := sub_pos.mpr (hab.trans hbc)
  have he : 0 < c^2 * (a+b) * (b+c)^2 * (g-h) := by
    rw [eq]
    positivity
  exact sub_pos.mp (pos_of_mul_pos_right he (by positivity))

/-- The weighted tail comparison in the preceding lemma. -/
theorem tailPositive {ι : Type*} (s : Finset ι) (m r : ι → ℝ) (b c : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hm : ∀ i ∈ s, 0 ≤ m i)
    (hr : ∀ i ∈ s, b*c ≤ r i) :
    0 < (1 + ∑ i ∈ s, m i*r i) + b*c*(1 - ∑ i ∈ s, m i) := by
  have he : b*c*(∑ i ∈ s, m i) ≤ ∑ i ∈ s, m i*r i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi ↦ by
      rw [mul_comm (b*c)]
      exact mul_le_mul_of_nonneg_left (hr i hi) (hm i hi)
  linarith [mul_nonneg hb hc]

/-- At the next column of the forward solve, older terms have decreased
and the right hand side has increased. The new multiplier is positive. -/
theorem forward {ι : Type*} (s : Finset ι) (ν f g : ι → ℝ)
    (d x u v : ℝ) (hd : 0 < d) (huv : u < v)
    (hn : ∀ j ∈ s, 0 ≤ ν j) (hf : ∀ j ∈ s, g j ≤ f j)
    (old : (∑ j ∈ s, ν j*f j) = u)
    (new : (∑ j ∈ s, ν j*g j) + d*x = v) :
    0 < x := by
  have he := sum_le_sum (s := s)
    (fun j hj ↦ mul_le_mul_of_nonneg_left (hf j hj) (hn j hj))
  exact pos_of_mul_pos_right (show 0 < d*x by linarith) hd.le

end AreaAlgebra.RadialStep
