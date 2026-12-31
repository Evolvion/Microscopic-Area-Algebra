import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entropy cost of a finite family of charges

The inputs are scalar response coefficients. Quantum data processing and
the existence of the expansion are analytic hypotheses, not axioms.
-/

open Finset
namespace AreaAlgebra.Capacity

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Test the susceptibility inequality on one explicit linear combination
of the centered charges. No independence of the perturbed state is needed. -/
theorem optimize (d v : ι → ℝ) (hv : ∀ i, 0 < v i) (Q : ℝ)
    (test : ∀ c : ι → ℝ, (∑ i, (2*c i*d i - c i^2*v i)) ≤ 2*Q) :
    (∑ i, d i^2/v i) ≤ 2*Q := by
  refine le_trans (le_of_eq ?_) (test (fun i ↦ d i/v i))
  refine sum_congr rfl fun i _ ↦ ?_
  have hi := hv i
  field_simp
  ring

/-- Each layer must be paid for even if some increments have opposite signs. -/
theorem variation (d v : ι → ℝ) (hv : ∀ i, 0 < v i) (Q : ℝ)
    (test : ∀ c : ι → ℝ, (∑ i, (2*c i*d i - c i^2*v i)) ≤ 2*Q) :
    (∑ i, |d i|)^2 ≤ 2*Q*(∑ i, v i) := by
  have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (r := fun i ↦ |d i|) (f := fun i ↦ d i^2/v i) (g := v)
    (fun i _ ↦ div_nonneg (sq_nonneg _) (hv i).le) (fun i _ ↦ (hv i).le)
    (fun i _ ↦ by rw [sq_abs, div_mul_cancel₀ _ (hv i).ne'])
  exact hc.trans (mul_le_mul_of_nonneg_right (optimize d v hv Q test)
    (sum_nonneg fun i _ ↦ (hv i).le))

/-- If each of n different preparations deposits at least c on its own
layer, keeping all fourth-order costs below Q requires this much variance. -/
theorem manyLayers (v : ι → ℝ) (c Q : ℝ)
    (test : ∀ i, c^2 ≤ 2*Q*v i) :
    Fintype.card ι * c^2 ≤ 2*Q*(∑ i, v i) := by
  rw [mul_sum]
  simpa using sum_le_sum (s := (univ : Finset ι)) (fun i _ ↦ test i)

/-- A dual certificate for any collection of rows of normalized losses.
The squared column norm and the linear pairing use the same test table b. -/
theorem lowerCertificate (a b : κ → ι → ℝ) (p : ι → ℝ) (μ : κ → ℝ)
    (Z K : ℝ) (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (hm : ∀ j, 0 ≤ μ j) (hu : ∑ j, μ j = 1)
    (hrow : ∀ j, Z ≤ ∑ i, a j i*b j i)
    (hcol : ∀ i, ∑ j, μ j*(b j i)^2 = Z)
    (hk : ∀ j, (∑ i, (a j i)^2/p i) ≤ K) : Z ≤ K := by
  have row : ∀ j, 2*Z ≤ K + ∑ i, p i*(b j i)^2 := by
    intro j
    calc
      _ ≤ 2 * ∑ i, a j i*b j i := by linarith [hrow j]
      _ ≤ (∑ i, (a j i)^2/p i) + ∑ i, p i*(b j i)^2 := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun i _ ↦ ?_
        have hi := hp i
        field_simp
        nlinarith only [sq_nonneg (a j i - p i*b j i)]
      _ ≤ _ := add_le_add_left (hk j) _
  have aux := sum_le_sum (s := univ)
    (fun j _ ↦ mul_le_mul_of_nonneg_left (row j) (hm j))
  have cols : (∑ j, μ j * ∑ i, p i*(b j i)^2) = Z := by
    simp_rw [mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ i, p i * ∑ j, μ j*(b j i)^2 := by
        refine sum_congr rfl fun i _ ↦ ?_
        rw [mul_sum]
        exact sum_congr rfl fun j _ ↦ by ring
      _ = Z := by simp_rw [hcol]; rw [← sum_mul, hn, one_mul]
  simp only [mul_add, sum_add_distrib, ← sum_mul, hu, one_mul, cols] at aux
  linarith
/-- Supporting line for s/(1+3s), with an exact square remainder. -/
theorem tangent (s y : ℝ) (hs : 0 < s) (hy : 0 < y) :
    s/(1+3*s) ≤ (s+3*y^2)/(1+3*y)^2 := by
  field_simp
  nlinarith only [sq_nonneg (s-y)]

/-- Bound on one row using the two telescoping sums of the radial
partition. Length zero is allowed for layers preceding this row. -/
theorem radialRow (a d s w : ι → ℝ) (y : ℝ) (hy : 0 < y) (h1 : y ≤ 1)
    (hs : ∀ i, 0 < s i) (hw : ∀ i, 0 < w i) (hd : ∀ i, 0 ≤ d i)
    (h₀ : ∑ i, d i = y) (h₂ : ∑ i, d i * s i = y^2)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i*y ≤ (1+y)*d i)
    (hweight : ∀ i, d i * (1+3*s i) ≤ w i * s i) :
    (∑ i, (a i)^2 / w i) ≤ 1 := by
  have point : ∀ i, (a i)^2 / w i * y^2 ≤
      (1+y)^2 * (d i * (s i + 3*y^2)/(1+3*y)^2) := by
    intro i
    have wi := hw i
    have si := hs i
    have di := hd i
    have bi := hb i
    have mi := mul_le_mul_of_nonneg_left (tangent _ _ si hy) di
    have qi : (a i*y)^2 ≤ ((1+y)*d i)^2 :=
      pow_le_pow_left₀ (mul_nonneg (ha i) hy.le) bi 2
    calc
      _ = (a i*y)^2 / w i := by ring
      _ ≤ ((1+y)*d i)^2 / w i := div_le_div_of_nonneg_right qi wi.le
      _ = (1+y)^2 * (d i * (d i/w i)) := by ring
      _ ≤ (1+y)^2 * (d i * (s i/(1+3*s i))) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        apply mul_le_mul_of_nonneg_left _ di
        exact (div_le_div_iff₀ wi (by linarith)).mpr (by simpa [mul_comm] using hweight i)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa [mul_div_assoc] using mi) (sq_nonneg _)
  have he := sum_le_sum (s := univ) (fun i _ ↦ point i)
  rw [← sum_mul, ← mul_sum, ← sum_div] at he
  simp_rw [mul_add (d _) _ _, sum_add_distrib, h₂, ← sum_mul, h₀] at he
  apply le_of_mul_le_mul_right _ (pow_pos hy 2)
  apply he.trans
  have hx : (1+y)^2 ≤ 1+3*y := by nlinarith
  calc
    _ = (1+y)^2 * y^2 / (1+3*y) := by field_simp
    _ ≤ _ := by
      rw [div_le_iff₀ (by linarith : 0 < 1+3*y)]
      nlinarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg y)]

/-- General convex mixtures never cost more than the most expensive row. -/
theorem mixture (a : κ → ι → ℝ) (p : ι → ℝ) (μ : κ → ℝ) (K : ℝ)
    (hp : ∀ i, 0 < p i) (hm : ∀ j, 0 ≤ μ j) (hu : ∑ j, μ j = 1)
    (hk : ∀ j, (∑ i, (a j i)^2/p i) ≤ K) :
    (∑ i, (∑ j, μ j*a j i)^2 / p i) ≤ K := by
  have h (i : ι) : (∑ j, μ j*a j i)^2 ≤ ∑ j, μ j*(a j i)^2 := by
    have hi := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (r := fun j ↦ μ j*a j i) (f := μ) (g := fun j ↦ μ j*(a j i)^2)
      (fun j _ ↦ hm j) (fun j _ ↦ mul_nonneg (hm j) (sq_nonneg _))
      (fun j _ ↦ le_of_eq (by ring))
    rwa [hu, one_mul] at hi
  calc
    _ ≤ ∑ i, (∑ j, μ j*(a j i)^2)/p i :=
      sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right (h i) (hp i).le
    _ = ∑ j, μ j * ∑ i, (a j i)^2/p i := by
      simp_rw [sum_div, mul_sum, mul_div_assoc]
      exact sum_comm
    _ ≤ ∑ j, μ j*K := sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hk j) (hm j)
    _ = K := by rw [← sum_mul, hu, one_mul]

end AreaAlgebra.Capacity
