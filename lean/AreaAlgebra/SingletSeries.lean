import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exceptional-charge mixed series

Indices start at zero in the sums, so k represents the mode k+1.
After reflection of each mode the mixed coefficient is 8/N² times
the weighted minimum. The sum over each new layer is exactly a
second harmonic number.
-/

open Finset Real
namespace AreaAlgebra.SingletSeries
noncomputable section

def u (k : ℕ) : ℝ := 1/((k:ℝ)+1)
def H (n : ℕ) := ∑ k ∈ range n, u k
def H₂ (n : ℕ) := ∑ k ∈ range n, (u k)^2
def tri (n i j : ℕ) := if i+j+2 ≤ n then u i * u j else 0
def triangle (n : ℕ) := ∑ i ∈ range n, ∑ j ∈ range n, tri n i j

theorem reflection {N k : ℝ} (hk : 0 < k) (hne : k < N) :
    N/(k*(N-k)) = 1/k + 1/(N-k) := by
  have hp := sub_pos.mpr hne
  field_simp
  ring

theorem diagonal {n i : ℕ} (hi : i < n) :
    u i * u (n-1-i) = (u i + u (n-1-i))*u n := by
  unfold u
  rw [show (↑(n-1-i) : ℝ) = (n:ℝ)-1-i by
    rw [Nat.cast_sub (by omega : i ≤ n-1), Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num]
  have hp : (0:ℝ) < n - 1 - i + 1 := by
    have h : (i:ℝ) < n := by exact_mod_cast hi
    linarith
  field_simp
  ring

theorem row (n i : ℕ) (hi : i < n) :
    ∑ j ∈ range n, tri (n+1) i j =
      (∑ j ∈ range n, tri n i j) + (u i + u (n-1-i))*u n := by
  rw [← diagonal hi, ← sub_eq_iff_eq_add', ← sum_sub_distrib]
  rw [sum_eq_single_of_mem (n-1-i) (mem_range.mpr (by omega))]
  · rw [tri, tri, ite_eq_left (by omega), ite_eq_right (by omega), sub_zero]
  · intro j _ hj
    unfold tri
    split_ifs <;> first | omega | simp

theorem trim (n : ℕ) (f : ℕ → ℕ → ℝ)
    (left : ∀ j ≤ n, f n j = 0) (right : ∀ i ≤ n, f i n = 0) :
    ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), f i j =
    ∑ i ∈ range n, ∑ j ∈ range n, f i j := by
  rw [sum_range_succ, sum_eq_zero (fun j hj ↦ left j (by
    have := mem_range.mp hj
    omega)), add_zero]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [sum_range_succ, right i (mem_range.mp hi).le, add_zero]

theorem triangleStep (n : ℕ) :
    triangle (n+1) = triangle n + (H n + H n)*u n := by
  unfold triangle H
  rw [trim n (tri (n+1)) (fun j _ ↦ ite_eq_right (by omega)) (fun i _ ↦ ite_eq_right (by omega)),
    sum_congr rfl (fun i hi ↦ row n i (mem_range.mp hi)), sum_add_distrib,
    ← sum_mul, sum_add_distrib, sum_range_reflect]

theorem triangleSum (n : ℕ) : triangle n = (H n)^2 - H₂ n := by
  induction n with
  | zero => simp [triangle, H, H₂]
  | succ n ih =>
    rw [triangleStep, ih]
    unfold H H₂
    rw [sum_range_succ, sum_range_succ]
    ring

def layer (n i j : ℕ) : ℝ :=
  (min ((i:ℝ)+1) (j+1) - max ((i:ℝ)+1+(j+1)-n) 0) * (u i * u j)

def S (n : ℕ) := ∑ i ∈ range n, ∑ j ∈ range n, layer n i j

theorem minimum (N k m : ℝ) :
    min k m - max (k+m-N) 0 = min (min k (N-k)) (min m (N-m)) := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem layerStep (n i j : ℕ) :
    layer (n+1) i j - layer n i j = u i * u j - tri n i j := by
  unfold layer tri
  push_cast
  split_ifs with h
  · have hh : (i:ℝ)+j+2 ≤ n := by exact_mod_cast h
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · have hh : (n:ℝ)+1 ≤ i+j+2 := by exact_mod_cast (show n+1 ≤ i+j+2 by omega)
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    ring

theorem sumStep (n : ℕ) : S (n+1) - S n = H₂ n := by
  have left (j : ℕ) (hj : j ≤ n) : layer (n+1) n j = 0 := by
    have h : (j:ℝ) ≤ n := by exact_mod_cast hj
    unfold layer
    push_cast
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  have right (i : ℕ) (hi : i ≤ n) : layer (n+1) i n = 0 := by
    have h : (i:ℝ) ≤ n := by exact_mod_cast hi
    unfold layer
    push_cast
    rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  unfold S
  rw [trim n _ left right, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib, layerStep]
  simp_rw [sum_sub_distrib, ← mul_sum, ← sum_mul]
  change H n * H n - triangle n = H₂ n
  rw [triangleSum]
  ring

theorem mixedSum (n : ℕ) : S (n+1) = (n+1:ℝ)*H₂ n - H n := by
  induction n with
  | zero => simp [S, layer, H, H₂]
  | succ n ih =>
    have step := sumStep (n+1)
    rw [ih] at step
    unfold H H₂ at *
    rw [sum_range_succ] at step
    rw [sum_range_succ, sum_range_succ]
    push_cast
    have h : (n+1:ℝ)*(u n)^2 = u n := by
      unfold u
      field_simp
    linarith

/-- Two absolutely summable remainder series contribute three copies
of ζ(3). Include the conversion from the disk to the line logarithm. -/
theorem constant (q z : ℝ) :
    q^2/27 + (8*(π^2/6)*(2*q)-8*(2*z + z))/108 =
      q^2/27 + 2*π^2*q/81 - 2*z/9 := by ring

end
end AreaAlgebra.SingletSeries
