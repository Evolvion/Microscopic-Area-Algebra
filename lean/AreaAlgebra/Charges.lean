import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Simultaneous charge assignments on a finite inclusion order

The coefficients may have either sign. These identities do not assert
positivity of individual charge increments or existence of a continuum limit.
-/

open Finset

namespace AreaAlgebra.Charges

/-- Every target on a finite partial order determines unique increments
whose sums over the principal lower sets give that target. -/
theorem simultaneous {ι : Type*} [Fintype ι] [PartialOrder ι] [DecidableLE ι]
    (s : ι → ℝ) : ∃! d : ι → ℝ, ∀ i, ∑ j ∈ univ.filter (fun j ↦ j ≤ i), d j = s i := by
  classical
  have split (i : ι) (f : ι → ℝ) :
      ∑ j ∈ univ.filter (fun j ↦ j ≤ i), f j =
        (∑ j ∈ univ.filter (fun j ↦ j < i), f j) + f i := by
    have h : (univ.filter (fun j ↦ j ≤ i)).erase i =
        univ.filter (fun j ↦ j < i) := by
      ext j
      simp [lt_iff_le_and_ne, and_comm]
    rw [← sum_erase_add _ f (a := i) (by simp), h]
  let W : WellFounded ((· < ·) : ι → ι → Prop) := wellFounded_lt
  let step (i : ι) (prev : ∀ j, j < i → ℝ) :=
    s i - ∑ j : ι, if h : j < i then prev j h else 0
  let d : ι → ℝ := W.fix (C := fun _ ↦ ℝ) step
  have formula (i : ι) : d i = s i - ∑ j ∈ univ.filter (fun j ↦ j < i), d j := by
    have recD := W.fix_eq (C := fun _ ↦ ℝ) step i
    change d i = s i - ∑ j : ι, if _ : j < i then d j else 0 at recD
    simpa only [sum_filter, dite_eq_ite] using recD
  refine ⟨d, ?_, ?_⟩
  · intro i
    rw [split, formula i, add_sub_cancel]
  · intro f hf
    funext i
    apply W.induction i
    intro k ih
    have h : (∑ j ∈ univ.filter (fun j ↦ j < k), f j) =
        ∑ j ∈ univ.filter (fun j ↦ j < k), d j :=
      sum_congr rfl fun j hj ↦ ih j (mem_filter.mp hj).2
    rw [formula k, ← hf k, split, h, add_sub_cancel_left]

/-- The product of charge and magnetic responses through first order,
with the exact remaining polynomial displayed. -/
theorem productIdentity (w s p r z : ℝ) (hw : 0 < w) :
    (w - z*s) * (1 - z*p/w + z^2*r) = w - z*(s+p) + z^2*(s*p/w + w*r - z*s*r) := by
  field_simp
  ring

/-- A nonnegative excess second-moment factor cannot reduce variance. -/
theorem variance (w v f : ℝ) (hv : 0 ≤ v) (hf : 0 ≤ f) :
    v ≤ (w^2 + v)*(1+f) - w^2 := by
  rw [le_sub_iff_add_le, add_comm v, mul_add, mul_one]
  exact le_add_of_nonneg_right (mul_nonneg (add_nonneg (sq_nonneg _) hv) hf)

end AreaAlgebra.Charges
