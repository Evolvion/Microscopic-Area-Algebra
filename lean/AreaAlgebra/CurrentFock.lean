import AreaAlgebra.CurrentWords
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Multiset

/-!
# Bosonic occupation space and its common mode domain

An occupation is any finitely supported family of natural numbers.
The Hilbert space includes arbitrary square-summable superpositions.
Creation and annihilation are coordinate formulas. They act on the
subspace where every finite word of such formulas is square-summable.
There is no bound on either the number of modes or particle count.
-/

open Set
open scoped Classical
namespace AreaAlgebra.CurrentFock
noncomputable section

abbrev Occ (ι : Type*) := ι →₀ ℕ
abbrev Wave (ι : Type*) := Occ ι → ℂ
abbrev Space (ι : Type*) := ↥(lp (fun _ : Occ ι ↦ ℂ) 2)

variable {ι : Type*}

def unit (i : ι) : Occ ι := Finsupp.single i 1

theorem atMode (i : ι) (m : Occ ι) : unit i ≤ m ↔ 0 < m i :=
  Finsupp.single_le_iff

theorem increment (m : Occ ι) (i : ι) : (m + unit i) i = m i + 1 := by
  simp [unit]

def up (i : ι) : Module.End ℂ (Wave ι) where
  toFun x m := (Real.sqrt (m i) : ℂ) * x (m - unit i)
  map_add' x y := by ext1; simp only [Pi.add_apply, mul_add]
  map_smul' c x := by ext1; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def down (i : ι) : Module.End ℂ (Wave ι) where
  toFun x m := (Real.sqrt (m i + 1) : ℂ) * x (m + unit i)
  map_add' x y := by ext1; simp only [Pi.add_apply, mul_add]
  map_smul' c x := by ext1; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem up_apply (i : ι) (x : Wave ι) (m : Occ ι) :
    up i x m = (Real.sqrt (m i) : ℂ) * x (m - unit i) := rfl

theorem down_apply (i : ι) (x : Wave ι) (m : Occ ι) :
    down i x m = (Real.sqrt (m i + 1) : ℂ) * x (m + unit i) := rfl

theorem up_step (i : ι) (x : Wave ι) (m : Occ ι) :
    up i x (m + unit i) = (Real.sqrt (m i + 1) : ℂ) * x m := by
  rw [up_apply, increment, Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]

theorem up_zero (i : ι) (x : Wave ι) {m : Occ ι} (h : m i = 0) : up i x m = 0 := by
  simp [up_apply, h]

def ket (m : Occ ι) : Wave ι := fun n ↦ if n = m then 1 else 0

theorem up_ket (i : ι) (m : Occ ι) :
    up i (ket m) = (Real.sqrt (m i + 1) : ℂ) • ket (m + unit i) := by
  funext n
  by_cases hn : 0 < n i
  · obtain ⟨l,rfl⟩ := exists_add_of_le ((atMode i n).mpr hn)
    rw [add_comm (unit i), up_step]
    by_cases h : l = m <;> simp [ket, h]
  · have hm : n ≠ m + unit i := by
      intro h
      rw [h, increment] at hn
      omega
    rw [up_zero i _ (Nat.eq_zero_of_not_pos hn)]
    simp [ket, hm]

theorem down_ket (i : ι) (m : Occ ι) :
    down i (ket m) = (Real.sqrt (m i) : ℂ) • ket (m - unit i) := by
  funext n
  by_cases hm : 0 < m i
  · obtain ⟨l,rfl⟩ := exists_add_of_le ((atMode i m).mpr hm)
    rw [add_comm (unit i), add_tsub_cancel_right, increment, Nat.cast_add, Nat.cast_one, down_apply]
    by_cases h : n = l <;> simp [ket, h]
  · have hn : n + unit i ≠ m := by
      intro h
      rw [← h, increment] at hm
      omega
    simp [down_apply, ket, hn, Nat.eq_zero_of_not_pos hm]

/-- Words are evaluated from the first instruction to the last. -/
def run : List (ι ⊕ ι) → Module.End ℂ (Wave ι)
  | [] => LinearMap.id
  | .inl i :: w => (run w).comp (up i)
  | .inr i :: w => (run w).comp (down i)

def core (ι : Type*) : Submodule ℂ (Space ι) where
  carrier := {x | ∀ w, Memℓp (run w x) 2}
  zero_mem' := by
    intro w
    rw [lp.coeFn_zero, map_zero]
    exact lp.memℓp (0 : Space ι)
  add_mem' := by
    intro x y hx hy w
    rw [lp.coeFn_add, map_add]
    exact (hx w).add (hy w)
  smul_mem' := by
    intro c x hx w
    rw [lp.coeFn_smul, map_smul]
    exact (hx w).const_smul _

abbrev Domain (ι : Type*) := ↥(core ι)

def embed (ι : Type*) : Domain ι →ₗᵢ[ℂ] Space ι := (core ι).subtypeₗᵢ

theorem ket_mem (m : Occ ι) (w : List (ι ⊕ ι)) : Memℓp (run w (ket m)) 2 := by
  induction w generalizing m with
  | nil =>
    have h := lp.memℓp (lp.single (E := fun _ : Occ ι ↦ ℂ) 2 m 1)
    rw [lp.coeFn_single] at h
    have hs : ket m = Pi.single m (1 : ℂ) := by
      funext n
      simp [ket, Pi.single_apply, eq_comm]
    rw [hs]
    exact h
  | cons s w ih =>
    cases s with
    | inl i =>
      rw [run, LinearMap.comp_apply, up_ket, map_smul]
      exact (ih _).const_smul _
    | inr i =>
      rw [run, LinearMap.comp_apply, down_ket, map_smul]
      exact (ih _).const_smul _

def state (m : Occ ι) : Domain ι :=
  ⟨⟨ket m, ket_mem m []⟩, ket_mem m⟩

def C (i : ι) : Module.End ℂ (Domain ι) where
  toFun x := ⟨⟨up i x.1, x.2 [.inl i]⟩, fun w ↦ x.2 (.inl i :: w)⟩
  map_add' x y := by
    apply Subtype.ext
    apply lp.ext
    change up i (⇑(x.1 + y.1)) = _
    rw [lp.coeFn_add, map_add]
    rfl
  map_smul' a x := by
    apply Subtype.ext
    apply lp.ext
    change up i (⇑(a • x.1)) = _
    rw [lp.coeFn_smul, map_smul]
    rfl

def A (i : ι) : Module.End ℂ (Domain ι) where
  toFun x := ⟨⟨down i x.1, x.2 [.inr i]⟩, fun w ↦ x.2 (.inr i :: w)⟩
  map_add' x y := by
    apply Subtype.ext
    apply lp.ext
    change down i (⇑(x.1 + y.1)) = _
    rw [lp.coeFn_add, map_add]
    rfl
  map_smul' a x := by
    apply Subtype.ext
    apply lp.ext
    change down i (⇑(a • x.1)) = _
    rw [lp.coeFn_smul, map_smul]
    rfl

theorem basis (m : Occ ι) :
    embed ι (state m) = lp.single 2 m 1 := by
  apply lp.ext
  funext n
  rw [lp.single_apply, Pi.single_apply]
  change ket m n = _
  simp [ket, eq_comm]

theorem create (i : ι) (m : Occ ι) :
    C i (state m) = (Real.sqrt (m i + 1) : ℂ) • state (m + unit i) := by
  apply Subtype.ext
  apply lp.ext
  exact up_ket i m

theorem annihilate (i : ι) (m : Occ ι) :
    A i (state m) = (Real.sqrt (m i) : ℂ) • state (m - unit i) := by
  apply Subtype.ext
  apply lp.ext
  exact down_ket i m

end
end AreaAlgebra.CurrentFock
