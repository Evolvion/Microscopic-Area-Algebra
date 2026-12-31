import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exceptional central charge

The current commutation calculation is performed in the paper. We
bound the mixed terms, recover the coefficient of the logarithm squared
and show why an upper bound on the total mass becomes impossible.
-/
open Filter Topology
namespace AreaAlgebra.UnitCharge

theorem mixed (N k m : ℝ) :
    min (N-k) (N-m) - max (N-m-k) 0 =
      min (min k (N-k)) (min m (N-m)) := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem quarter {N k m : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hu : 2*k ≤ N) (hv : 2*m ≤ N) :
    2*min k m/(k*(N-k)*m*(N-m)) ≤ 8/N^2 * (1/max k m) := by
  have hn : 0 < N := by linarith
  have hk' : 0 < N-k := by linarith
  have hm' : 0 < N-m := by linarith
  have h : N*N ≤ 2*(N-k)*(2*(N-m)) :=
    mul_le_mul (by linarith) (by linarith) hn.le (by linarith)
  rcases le_total k m with hkm | hkm
  · rw [min_eq_left hkm, max_eq_right hkm]
    field_simp
    nlinarith
  · rw [min_eq_right hkm, max_eq_left hkm]
    field_simp
    nlinarith

noncomputable def square (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, 1/((max i j : ℕ)+1 : ℝ)

theorem step (n : ℕ) :
    square (n+1) = square n + n*(1/(n+1:ℝ)) + 1 := by
  have row : ∀ i ∈ Finset.range n, (1:ℝ)/((max i n : ℕ)+1 : ℝ) = 1/(n+1:ℝ) :=
    fun i hi ↦ by rw [max_eq_right (Finset.mem_range.mp hi).le]
  have col : ∀ j ∈ Finset.range (n+1), (1:ℝ)/((max n j : ℕ)+1 : ℝ) = 1/(n+1:ℝ) :=
    fun j hj ↦ by rw [max_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  unfold square
  rw [Finset.sum_range_succ, Finset.sum_congr rfl col]
  simp_rw [Finset.sum_range_succ (n := n)]
  rw [Finset.sum_add_distrib, Finset.sum_congr rfl row]
  simp
  field_simp

theorem squareBound (n : ℕ) : square n ≤ 2*n := by
  induction n with
  | zero => simp [square]
  | succ n ih =>
    rw [step]
    push_cast
    have hn : (n:ℝ)*(1/(n+1:ℝ)) ≤ 1 := by
      rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
      linarith
    linarith

/-- Two equal and two mixed indices in the squared norm after singlet
projection. The block variable is twice the line logarithm. -/
theorem noise (L M : ℝ) :
    (3*(2*(2*L)^2) + 6*M)/9/72 = L^2/27 + M/108 := by ring

/-- Compare the Euler integral with the weight-one expression. -/
theorem bracket {z t : ℝ} (hz : 0 ≤ z) (hz' : z < 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ z*t*(1-t)/(1-z*t) ∧ z*t*(1-t)/(1-z*t) ≤ 1 := by
  have h : 0 < 1-z*t := by nlinarith
  have hk : 0 ≤ 1-t := by linarith
  refine ⟨by positivity, (div_le_iff₀ h).mpr ?_⟩
  nlinarith [mul_nonneg hz (sq_nonneg (1-t))]

theorem powers {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    x^n ≤ x := by
  simpa using pow_le_pow_of_le_one h h' hn

/-- A logarithm-squared lower bound contradicts summable positive
sector weights when every normalized block is bounded by the log. -/
theorem infiniteMass {μ : ℕ → ℝ} {K : ℝ → ℕ → ℝ}
    (hm : ∀ j, 0 ≤ μ j)
    (block : ∀ l > 0, ∀ j, 0 ≤ K l j ∧ K l j ≤ l)
    (singlet : ∀ l > 0, 2/3*l^2 ≤ ∑' j, μ j * K l j) :
    ¬Summable μ := by
  intro hs
  let M := ∑' j, μ j
  let L := 2*M + 1
  have hM : 0 ≤ M := tsum_nonneg hm
  have hL : 0 < L := by unfold L; positivity
  have hle : ∀ j, μ j * K L j ≤ μ j * L :=
    fun j ↦ mul_le_mul_of_nonneg_left (block L hL j).2 (hm j)
  have ht := Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (hm j) (block L hL j).1) hle (hs.mul_right L)
  have hu := (singlet L hL).trans (ht.tsum_le_tsum hle (hs.mul_right L))
  rw [tsum_mul_right] at hu
  change 2/3*L^2 ≤ M*L at hu
  unfold L at hu
  nlinarith

end AreaAlgebra.UnitCharge
