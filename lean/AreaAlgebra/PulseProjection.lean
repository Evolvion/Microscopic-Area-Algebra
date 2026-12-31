import AreaAlgebra.StressSeries
import Mathlib.Data.Nat.Choose.Sum

/-!
# The cost of a smooth exterior test

Angular coefficients and moment cancellation under inversion, the
squared norm of a local functional and the resulting series for B_g.
Sector identification, convergence of the inverse-energy vector and
the exterior regularity used to prove the moment conditions are inputs.
-/

open Real AreaAlgebra.StressSeries

namespace AreaAlgebra.PulseProjection
noncomputable section

def fact (j : ℕ) : ℝ := (Nat.factorial j : ℝ)

theorem factPos (j : ℕ) : 0 < fact j := by
  unfold fact
  exact_mod_cast Nat.factorial_pos j

theorem choose {j n : ℕ} (hj : j ≤ n) :
    (n.choose j : ℝ) = fact n / (fact j * fact (n-j)) := by
  rw [eq_div_iff (mul_pos (factPos _) (factPos _)).ne', ← mul_assoc]
  unfold fact
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj

/-- After putting m=n-k-l, the terms of lower degree under inversion
are multiples of this alternating sum. -/
theorem cancel {m : ℕ} (hm : 0 < m) :
    ∑ i ∈ Finset.range (m+1), (-1:ℝ)^i / (fact i * fact (m-i)) = 0 := by
  have he : ((-1:ℝ)+1)^m = 0 := by rw [neg_add_cancel, zero_pow hm.ne']
  rw [add_pow] at he
  apply mul_left_cancel₀ (factPos m).ne'
  rw [mul_zero, Finset.mul_sum, ← he]
  apply Finset.sum_congr rfl
  intro i hi
  rw [one_pow, choose (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  ring

theorem binomialFactor {n j : ℕ} (hj : j ≤ n) :
    ((n+3).choose j:ℝ) * ((n+3).choose (n-j):ℝ) * fact (j+3) * fact (n-j+3) =
       fact (n+3)^2 / fact n * n.choose j := by
  rw [choose (show j ≤ n+3 by omega), choose (show n-j ≤ n+3 by omega), choose hj,
      show n+3-j = n-j+3 by omega, show n+3-(n-j) = j+3 by omega]
  have h₀ := factPos j
  have h₁ := factPos (n-j)
  have h₂ := factPos (n-j+3)
  have h₃ := factPos (j+3)
  have h₄ := factPos n
  field_simp

theorem source (n : ℕ) (u v : ℝ) :
    (∑ j ∈ Finset.range (n+1), (-1:ℝ)^(n-j) * (u^j * v^(n-j)) *
      (((n+3).choose j:ℝ) * ((n+3).choose (n-j):ℝ) * fact (j+3) * fact (n-j+3))) =
    fact (n+3)^2 / fact n * (u-v)^n := by
  rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [binomialFactor (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), neg_eq_neg_one_mul v,
    mul_pow]
  ring

theorem poleDifference {x y z : ℝ} (hy : x < y) (hz : x < z) :
    1/(y-x) - 1/(z-x) = (z-y)/((y-x)*(z-x)) := by
  have h₁ := sub_pos.mpr hy
  have h₂ := sub_pos.mpr hz
  field_simp
  ring

theorem sector {c R : ℝ} (hc : 0 < c) (hr : 0 < R) (I : ℝ) :
    (R*c^2/(288*π^2))^2 * I / (R*c^2/(1152*π^3)) = 4*(c^2/(288*π))*R*I := by
  field_simp
  ring


def weighted (I : ℕ → ℝ) (i : ℕ) := ratio (weight i) * I i
def full (c : ℝ) (I : ℕ → ℝ) (i : ℕ) := (1 + ratio (weight i)/c)*I i

theorem affine {I : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hn : ∀ i, 0 ≤ I i)
    (ht : Summable (full c I)) :
    Summable I ∧ Summable (weighted I) ∧
    HasSum (full c I) ((∑' i, I i) + (∑' i, weighted I i)/c) := by
  have hi : Summable I := Summable.of_nonneg_of_le hn (fun i ↦ by
    have hr := (ratioBounds (weightBound i)).1
    exact le_mul_of_one_le_left (hn i) (le_add_of_nonneg_right (div_nonneg hr.le hc.le))) ht
  have hw : Summable (weighted I) := Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (ratioBounds (weightBound i)).1.le (hn i))
    (fun i ↦ mul_le_mul_of_nonneg_right (ratioBounds (weightBound i)).2 (hn i))
    (hi.mul_left (22/5))
  refine ⟨hi,hw,?_⟩
  convert hi.hasSum.add (hw.hasSum.div_const c) using 1
  funext i
  unfold full weighted
  ring

theorem strictRatio {I : ℕ → ℝ} (hn : ∀ i, 0 ≤ I i) (h₀ : 0 < I 0) (h₁ : 0 < I 1)
    (hi : Summable I) (hw : Summable (weighted I)) :
    0 < (∑' i, weighted I i)/(∑' i, I i) ∧ (∑' i, weighted I i)/(∑' i, I i) < 22/5 := by
  have hI := hi.tsum_pos hn 0 h₀
  have hJ := hw.tsum_pos
    (fun i ↦ mul_nonneg (ratioBounds (weightBound i)).1.le (hn i)) 0
    (mul_pos (ratioBounds (weightBound 0)).1 h₀)
  have he : ratio (weight 1) < 22/5 := by norm_num [weight,ratio,denominator,eigen]
  refine ⟨div_pos hJ hI, (div_lt_iff₀ hI).mpr ?_⟩
  rw [← tsum_mul_left]
  exact hw.tsum_lt_tsum (fun i ↦ mul_le_mul_of_nonneg_right
    (ratioBounds (weightBound i)).2 (hn i)) (mul_lt_mul_of_pos_right he h₁)
    (hi.mul_left _)

/-- Write A for the sum of residual norms and T for the weighted sum. -/
theorem onePulse {A T c B : ℝ} (ha : 0 < A) (ht : 0 < T) (hc : 0 < c)
    (hb : B = c^2/(288*π)*(A+T/c)) (P θ : ℝ) :
    (1-θ)^2*(c*P/24)^2/(4*B) = (1-θ)^2*(π*P^2/(8*A))/(1+T/A/c) := by
  rw [hb]
  field_simp
  ring

theorem pointFactor {I s : ℝ} (hi : 0 < I) (hs : 0 < s) :
    π*(8/45/s^4)^2/(8*(140*I)) = 2*π/(70875*s^8*I) := by
  field_simp
  ring

end
end AreaAlgebra.PulseProjection
