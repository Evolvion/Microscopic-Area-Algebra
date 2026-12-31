import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact optimality from a finite equalizing certificate

The matrix and the two unnormalized vectors are inputs. This argument
does not require a square matrix, full rank, or strict positivity of
the row multipliers. Positivity of the column weights is essential.
-/

open Finset

namespace AreaAlgebra.Equalizer

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A row has cost one under the unnormalized weights. The column
identities give the slope of the weighted sum of row costs. -/
structure Certificate (A : κ → ι → ℝ) (w : ι → ℝ) (ν : κ → ℝ) : Prop where
  positive : ∀ i, 0 < w i
  nonnegative : ∀ j, 0 ≤ ν j
  rows : ∀ j, ∑ i, A j i ^ 2 / w i = 1
  columns : ∀ i, ∑ j, ν j * A j i ^ 2 = w i ^ 2

variable {A : κ → ι → ℝ} {w : ι → ℝ} {ν : κ → ℝ}

/-- First sum by columns. This identity holds for any choice of
denominators in Lean's field arithmetic. -/
theorem weightedCost (h : Certificate A w ν) (p : ι → ℝ) :
    (∑ j, ν j * (∑ i, A j i ^ 2 / p i)) = ∑ i, w i ^ 2 / p i := by
  simp_rw [mul_sum, ← mul_div_assoc]
  rw [sum_comm]
  simp_rw [← sum_div, h.columns]

/-- The two vectors have the same total mass. -/
theorem totalMass (h : Certificate A w ν) : ∑ j, ν j = ∑ i, w i := by
  calc
    _ = ∑ j, ν j * (∑ i, A j i ^ 2 / w i) := by simp_rw [h.rows, mul_one]
    _ = ∑ i, w i ^ 2 / w i := weightedCost h w
    _ = _ := sum_congr rfl fun i _ ↦ by
      rw [sq, mul_div_cancel_right₀ _ (h.positive i).ne']

/-- Normalization gives a positive allocation and the same cost on all rows. -/
theorem equalizes (h : Certificate A w ν) (hw : 0 < ∑ i, w i) :
    (∀ i, 0 < w i / ∑ k, w k) ∧
    (∑ i, w i / ∑ k, w k) = 1 ∧
    ∀ j, (∑ i, A j i ^ 2 / (w i / ∑ k, w k)) = ∑ k, w k := by
  refine ⟨fun i ↦ div_pos (h.positive i) hw, ?_, ?_⟩
  · rw [← sum_div, div_self hw.ne']
  · intro j
    calc
      _ = (∑ i, A j i ^ 2 / w i) * ∑ k, w k := by
        rw [sum_mul]
        exact sum_congr rfl fun i _ ↦ by rw [div_div_eq_mul_div, div_mul_eq_mul_div]
      _ = _ := by rw [h.rows, one_mul]

/-- The excess weighted cost of a competing allocation is a sum of
squared deviations. This gives a quantitative stability identity. -/
theorem residualIdentity (h : Certificate A w ν) {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1) :
    (∑ j, ν j * (∑ i, A j i ^ 2 / p i)) =
      (∑ i, w i) ^ 2 + ∑ i, (w i - (∑ k, w k) * p i) ^ 2 / p i := by
  let W := ∑ i, w i
  have expand (i : ι) : w i ^ 2 / p i =
      (w i - W * p i) ^ 2 / p i + 2 * W * w i - W ^ 2 * p i := by
    have hi := hp i
    field_simp
    ring
  rw [weightedCost h p]
  simp_rw [expand]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hn]
  unfold W
  ring

/-- A common row ceiling controls all the deviations simultaneously. -/
theorem residualBound (h : Certificate A w ν) {p : ι → ℝ} {K : ℝ}
    (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (hk : ∀ j, (∑ i, A j i ^ 2 / p i) ≤ K) :
    (∑ i, (w i - (∑ k, w k) * p i) ^ 2 / p i) ≤
      (∑ i, w i) * (K - ∑ i, w i) := by
  have hs := sum_le_sum (s := univ)
    (fun j _ ↦ mul_le_mul_of_nonneg_left (hk j) (h.nonnegative j))
  rw [residualIdentity h hp hn, ← sum_mul, totalMass h] at hs
  linarith only [hs]

/-- Every feasible ceiling is at least the certified value. At equality
every coordinate agrees with the normalized certificate. The existence
of a normalized competitor ensures that the index set is nonempty. -/
theorem optimality (h : Certificate A w ν) {p : ι → ℝ} {K : ℝ}
    (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (hk : ∀ j, (∑ i, A j i ^ 2 / p i) ≤ K) :
    (∑ i, w i) ≤ K ∧ (K = ∑ i, w i → p = fun i ↦ w i / ∑ k, w k) := by
  have hw : 0 < ∑ i, w i := by
    apply sum_pos (fun i _ ↦ h.positive i)
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, sum_empty] at hn
    exact zero_ne_one hn
  have hnn (i : ι) (_ : i ∈ (univ : Finset ι)) :
      0 ≤ (w i - (∑ k, w k) * p i) ^ 2 / p i :=
    div_nonneg (sq_nonneg _) (hp i).le
  have hbound := residualBound h hp hn hk
  constructor
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((sum_nonneg hnn).trans hbound) hw)
  · intro heq
    rw [heq, sub_self, mul_zero] at hbound
    have hall := (sum_eq_zero_iff_of_nonneg hnn).mp (le_antisymm hbound (sum_nonneg hnn))
    funext i
    have hi := (div_eq_zero_iff.mp (hall i (mem_univ i))).resolve_right (hp i).ne'
    apply (eq_div_iff hw.ne').mpr
    rw [mul_comm]
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hi)).symm

/-- Existence and uniqueness at the optimal cost. -/
theorem uniqueAllocation (h : Certificate A w ν) (hw : 0 < ∑ i, w i) :
    ∃! p : ι → ℝ, (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧
      ∀ j, (∑ i, A j i ^ 2 / p i) ≤ ∑ k, w k := by
  obtain ⟨hp, hn, he⟩ := equalizes h hw
  refine ⟨fun i ↦ w i / ∑ k, w k, ⟨hp, hn, fun j ↦ (he j).le⟩, ?_⟩
  rintro p ⟨hp', hn', hk⟩
  exact (optimality h hp' hn' hk).2 rfl

end AreaAlgebra.Equalizer
