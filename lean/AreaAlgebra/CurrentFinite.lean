import AreaAlgebra.CurrentFock

/-!
# Finite total particle number

A bound on total occupation does not bound the number of occupied
coordinate labels across a superposition. Reindexing handles this
infinite degeneracy without choosing a finite box in momentum.
-/

open Set
open scoped Classical
namespace AreaAlgebra.CurrentFinite
open CurrentFock
noncomputable section

variable {ι : Type*} {x : Wave ι} {n : ℕ}

theorem mem {α : Type*} {v : α → ℂ} :
    Memℓp v 2 ↔ Summable (fun m ↦ ‖v m‖^2) := by
  simpa using memℓp_gen_iff (E := fun _ ↦ ℂ) (f := v) (by norm_num : 0 < (2:ENNReal).toReal)

def Cut (n : ℕ) (x : Wave ι) := ∀ m, n < Finsupp.degree m → x m = 0

theorem weighted (h : Cut n x) (hx : Memℓp x 2) (i : ι) :
    Summable fun m ↦ ((m i : ℝ) + 1) * ‖x m‖^2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) ?_
    ((mem.mp hx).mul_left ((n:ℝ) + 1))
  intro m
  rcases le_or_gt (Finsupp.degree m) n with le|gt
  · have hi : m i ≤ n := (Finsupp.le_degree i m).trans le
    exact mul_le_mul_of_nonneg_right (by gcongr) (sq_nonneg _)
  · simp [h _ gt]

theorem create (h : Cut n x) (hx : Memℓp x 2) (i : ι) :
    Cut (n+1) (up i x) ∧ Memℓp (up i x) 2 := by
  have off : ∀ m ∉ range (fun l ↦ l + unit i), up i x m = 0 := by
    intro m hm
    apply up_zero
    by_contra hn
    exact hm ⟨m - unit i, tsub_add_cancel_of_le ((atMode i m).mpr (Nat.pos_of_ne_zero hn))⟩
  have inj : Function.Injective (fun m ↦ m + unit i) := fun _ _ e ↦ add_right_cancel e
  constructor
  · intro m hm
    by_cases hr : m ∈ range (fun l ↦ l + unit i)
    · obtain ⟨l,rfl⟩ := hr
      simp only [map_add, unit, Finsupp.degree_single] at hm
      rw [up_step, h l (by omega), mul_zero]
    · exact off m hr
  · rw [mem]
    apply (inj.summable_iff (fun m hm ↦ by simp [off m hm])).mp
    simpa only [Function.comp_def, up_step, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity : 0 ≤ (_:ℕ) + (1:ℝ))]
      using weighted h hx i

theorem remove (h : Cut n x) (hx : Memℓp x 2) (i : ι) :
    Cut n (down i x) ∧ Memℓp (down i x) 2 := by
  constructor
  · intro m hm
    have le : n < Finsupp.degree (m + unit i) := by
      rw [map_add]
      exact lt_of_lt_of_le hm (Nat.le_add_right _ _)
    rw [down_apply, h _ le, mul_zero]
  · have inj : Function.Injective (fun m ↦ m + unit i) := fun _ _ e ↦ add_right_cancel e
    rw [mem]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) ?_
      ((weighted h hx i).comp_injective inj)
    intro m
    simp only [Function.comp_apply, down_apply, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity : 0 ≤ (_:ℕ) + (1:ℝ)),
      increment, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)

theorem words (h : Cut n x) (hx : Memℓp x 2) (w : List (ι ⊕ ι)) :
    Memℓp (run w x) 2 := by
  induction w generalizing n x with
  | nil => exact hx
  | cons s w ih =>
    cases s with
    | inl i => exact ih (create h hx i).1 (create h hx i).2
    | inr i => exact ih (remove h hx i).1 (remove h hx i).2

end
end AreaAlgebra.CurrentFinite
