import AreaAlgebra.CurrentFock

/-!
# Free current modes on the occupation Hilbert space

Adjunction follows by reindexing an absolutely summable inner product.
The commutator is computed coordinate by coordinate, including the
boundary at occupation zero. Every occupation basis vector is a finite
creation word up to a nonzero constant.
-/

open Set
open scoped Classical
namespace AreaAlgebra.CurrentBoson
open CurrentFock CurrentTransfer
noncomputable section

variable {ι : Type*}

theorem orthogonal (m n : Occ ι) :
    inner ℂ (state m) (state n) = if m = n then 1 else 0 := by
  rw [← (embed ι).inner_map_map, basis, basis, lp.inner_single_left, lp.single_apply]
  simp [Pi.single_apply]

theorem vacuum (i : ι) : A i (state 0) = 0 := by
  simp [annihilate]

theorem single (i : ι) : C i (state 0) = state (unit i) := by
  simp [create]

theorem two (i j : ι) :
    inner ℂ (C i (state 0)) (C j (state 0)) = if i = j then 1 else 0 := by
  rw [single, single, orthogonal]
  have h : Function.Injective (unit : ι → Occ ι) :=
    Finsupp.single_left_injective (one_ne_zero : (1:ℕ) ≠ 0)
  simp only [h.eq_iff]

/-- Every nonzero term on the left has a unique predecessor. -/
theorem adj (i : ι) (x y : Domain ι) :
    inner ℂ (C i x) y = inner ℂ x (A i y) := by
  let l (m : Occ ι) := inner ℂ (up i x.1 m) (y.1 m)
  let r (m : Occ ι) := inner ℂ (x.1 m) (down i y.1 m)
  have hl : HasSum l (inner ℂ (C i x) y) := lp.hasSum_inner (C i x).1 y.1
  have hr : HasSum r (inner ℂ x (A i y)) := lp.hasSum_inner x.1 (A i y).1
  have inj : Function.Injective (fun m ↦ m + unit i) := fun _ _ h ↦ add_right_cancel h
  have zero : ∀ m ∉ range (fun n ↦ n + unit i), l m = 0 := by
    intro m hm
    have hz : m i = 0 := by
      by_contra h
      exact hm ⟨m - unit i, tsub_add_cancel_of_le ((atMode i m).mpr (Nat.pos_of_ne_zero h))⟩
    simp only [l, up_zero i _ hz, inner_zero_left]
  have eq : l ∘ (fun m ↦ m + unit i) = r := by
    funext m
    simp only [Function.comp_apply, l, r, up_step, down_apply, RCLike.inner_apply',
      map_mul, Complex.conj_ofReal]
    ring
  exact ((inj.hasSum_iff zero).mpr hl).unique (eq.symm ▸ hr)

theorem diagonal (i : ι) (x : Wave ι) (m : Occ ι) :
    down i (up i x) m = up i (down i x) m + x m := by
  have s (n : ℝ) (hn : 0 ≤ n) : (Real.sqrt n : ℂ) * (Real.sqrt n : ℂ) = n := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hn]
  rw [down_apply, up_step, ← mul_assoc, s _ (by positivity)]
  by_cases hz : m i = 0
  · simp [up_zero i _ hz, hz]
  · have hm := (atMode i m).mpr (Nat.pos_of_ne_zero hz)
    have h : ((m - unit i) i : ℝ) + 1 = m i := by
      rw [Finsupp.tsub_apply, unit, Finsupp.single_eq_same, Nat.cast_sub (Nat.pos_of_ne_zero hz)]
      simp
    rw [up_apply, down_apply, tsub_add_cancel_of_le hm, h, ← mul_assoc (Real.sqrt (m i) : ℂ),
      s _ (by positivity)]
    push_cast
    ring

theorem distinct {i j : ι} (h : i ≠ j) (x : Wave ι) (m : Occ ι) :
    down i (up j x) m = up j (down i x) m := by
  have eq : m + unit i - unit j = m - unit j + unit i := by
    ext a
    by_cases ha : a = i
    · subst a
      simp [unit, Finsupp.tsub_apply, Finsupp.single_eq_of_ne h]
    · simp [unit, Finsupp.tsub_apply, Finsupp.single_eq_of_ne ha]
  rw [down_apply, up_apply, up_apply, down_apply, eq]
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, unit, Finsupp.single_eq_of_ne h,
    Finsupp.single_eq_of_ne h.symm, add_zero, tsub_zero]
  ring

theorem commutator (i j : ι) (x : Domain ι) :
    A i (C j x) = C j (A i x) + inner ℂ (C i (state 0)) (C j (state 0)) • x := by
  rw [two]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, one_smul]
    exact Subtype.ext (lp.ext (funext (diagonal i x.1)))
  · rw [ite_eq_right h, zero_smul, add_zero]
    exact Subtype.ext (lp.ext (funext (distinct h x.1)))

/-- An instance of the free field used by the projection theorem. -/
def field (ι : Type*) : Field ι (Domain ι) where
  Ω := state 0
  C := C
  A := A
  vac := vacuum
  adj := adj
  ccr := commutator

def span (ι : Type*) : Submodule ℂ (Space ι) :=
  Submodule.span ℂ (range fun w ↦ embed ι (CurrentWords.word (field ι) w))

theorem generated (m : Occ ι) :
    ∃ (w : List ι) (z : ℂ), z ≠ 0 ∧ CurrentWords.word (field ι) w = z • state m := by
  have step (m : Occ ι) (i : ι)
      (hm : ∃ (w : List ι) (z : ℂ), z ≠ 0 ∧ CurrentWords.word (field ι) w = z • state m) :
      ∃ (w : List ι) (z : ℂ), z ≠ 0 ∧ CurrentWords.word (field ι) w = z • state (m + unit i) := by
    obtain ⟨w,z,hn,h⟩ := hm
    refine ⟨i :: w, z * (Real.sqrt (m i + 1) : ℂ), mul_ne_zero hn ?_, ?_⟩
    · exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    · change C i (CurrentWords.word (field ι) w) = _
      rw [h, map_smul, create, mul_smul]
  induction m using Finsupp.induction with
  | zero => exact ⟨[],1,one_ne_zero,(one_smul ℂ _).symm⟩
  | single_add i n m _ _ hm =>
    clear * - step i n m hm
    induction n with
    | zero => simpa using hm
    | succ n ih =>
      rw [Finsupp.single_add, add_right_comm]
      exact step _ i ih

theorem total (ι : Type*) :
    Dense (↑(Submodule.span ℂ (range fun w ↦ embed ι (CurrentWords.word (field ι) w))) :
      Set (Space ι)) := by
  let b : HilbertBasis (Occ ι) ℂ (Space ι) := .ofRepr (LinearIsometryEquiv.refl ℂ _)
  have sub : Submodule.span ℂ (range b) ≤ span ι := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m,rfl⟩
    obtain ⟨w,z,hn,hw⟩ := generated m
    have h : embed ι (CurrentWords.word (field ι) w) ∈ span ι :=
      Submodule.subset_span (mem_range_self w)
    rw [hw, map_smul, basis] at h
    change b m ∈ span ι
    rw [← b.repr_symm_single]
    change (lp.single (E := fun _ : Occ ι ↦ ℂ) 2 m 1) ∈ span ι
    simpa [inv_smul_smul₀ hn] using (span ι).smul_mem z⁻¹ h
  intro x
  apply closure_mono (SetLike.coe_subset_coe.mpr sub)
  change x ∈ (Submodule.span ℂ (range b)).topologicalClosure
  rw [b.dense_span]
  exact Submodule.mem_top

end
end AreaAlgebra.CurrentBoson
