import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Absolute errors in the compensating means in units of the outer cost.
Here 0 is the inner endpoint. A sampled test has n entries indexed by
0 through n-1 and an additional final zero at n.
-/

open Finset
namespace AreaAlgebra.Precision

/-- A common target works for all fractions between 0 and 1 exactly
when the allowed error covers at least half the unit interval. -/
theorem threshold (η : ℝ) :
    (∃ c : ℝ, ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |c-x| ≤ η) ↔ 1/2 ≤ η := by
  constructor
  · rintro ⟨c, h⟩
    linarith only [(abs_le.mp (h 0 le_rfl zero_le_one)).2,
      (abs_le.mp (h 1 zero_le_one le_rfl)).1]
  · intro h
    refine ⟨1-η, fun x hx hx1 ↦ abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith

/-- Variation of a unimodal test with the final drop included. -/
theorem variation (n k : ℕ) (b : ℕ → ℝ) (hk : k ≤ n)
    (h₀ : 0 ≤ b 0) (hn : b n = 0)
    (up : ∀ i, i < k → b i ≤ b (i+1))
    (down : ∀ i, k ≤ i → i < n → b (i+1) ≤ b i) :
    (∑ i ∈ range n, |b i - b (i+1)|) ≤ 2*b k := by
  let f := fun i ↦ if i < k then b i else 2*b k - b i
  have he (i : ℕ) (hi : i ∈ range n) :
      |b i - b (i+1)| = f (i+1) - f i := by
    unfold f
    by_cases h : i < k
    · rw [ite_eq_left h, abs_of_nonpos (sub_nonpos.mpr (up i h))]
      rcases (Nat.succ_le_of_lt h).eq_or_lt with he | he
      · rw [show i+1 = k from he, ite_eq_right (lt_irrefl _)]
        ring
      · rw [ite_eq_left he]
        ring
    · rw [ite_eq_right h, ite_eq_right (not_lt.mpr ((le_of_not_gt h).trans (Nat.le_succ i))),
        abs_of_nonneg (sub_nonneg.mpr (down i (le_of_not_gt h) (mem_range.mp hi)))]
      ring
  rw [sum_congr rfl he, sum_range_sub]
  unfold f
  rw [ite_eq_right (not_lt.mpr hk), hn]
  split_ifs with h
  · linarith
  · have := Nat.eq_zero_of_le_zero (le_of_not_gt h)
    subst k
    linarith
/-- On a finite grid no measurable selection of approximate targets
is needed. The cumulative error disappears before averaging the test. -/
theorem signedError (n : ℕ) (b err : ℕ → ℝ) (η m : ℝ)
    (hη : 0 ≤ η) (h₀ : err 0 = 0) (hn : b n = 0)
    (he : ∀ i < n, |err (i+1)| ≤ η)
    (hv : (∑ i ∈ range n, |b i - b (i+1)|) ≤ 2*m) :
    |∑ i ∈ range n, (err (i+1)-err i)*b i| ≤ 2*m*η := by
  have byParts : (∑ i ∈ range n, (err (i+1)-err i)*b i) =
      ∑ i ∈ range n, err (i+1)*(b i-b (i+1)) := by
    have aux (i : ℕ) : (err (i+1)-err i)*b i =
        err (i+1)*(b i-b (i+1)) + (err (i+1)*b (i+1)-err i*b i) := by ring
    simp_rw [aux, sum_add_distrib]
    rw [sum_range_sub (fun i ↦ err i*b i), hn, h₀, mul_zero, zero_mul, sub_zero, add_zero]
  rw [byParts]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right hv hη)
  rw [sum_mul]
  exact sum_le_sum fun i hi ↦ by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (he i (mem_range.mp hi)) (abs_nonneg _)

/-- The coefficient obtained by the annular test equals the norm cost
of the clipped exponential profile when the tangency equation holds. -/
theorem matchingCoefficient (m τ η : ℝ) (ht : m*(1+τ) = 1-2*η) :
    m-m^2/2-2*m*η = m^2*(τ+1/2) := by
  nlinarith only [congrArg (fun x ↦ m*x) ht]

/-- The nonasymptotic lower bound after integration of the test
and use of the profile comparison. -/
theorem integratedLower (K L m τ η A B : ℝ) (hL : 0 ≤ L)
    (ht : m*(1+τ) = 1-2*η)
    (pairing : L*(m-m^2/2) - 2*m ≤ A)
    (energy : B ≤ m^2*(τ+1/2))
    (certificate : 2*(A-L*(2*m*η))-L*B ≤ K) :
    L*(m^2*(τ+1/2))-4*m ≤ K := by
  have h := congrArg (fun x ↦ L*x) (matchingCoefficient m τ η ht)
  nlinarith only [pairing, certificate, h, mul_le_mul_of_nonneg_left energy hL]

end AreaAlgebra.Precision
