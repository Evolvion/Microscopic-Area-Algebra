import AreaAlgebra.CurrentFinite

/-!
# Number truncation for the field estimate

The finite particle bound below is used only before passing to the
limit. Neither membership in the form domain of the number operator
nor a lower bound on momentum is required in the limiting estimate.
-/

open Filter Topology Set
open scoped Classical ComplexConjugate
namespace AreaAlgebra.CurrentTruncation
open CurrentFock
noncomputable section

abbrev Seq (ι : Type*) := ↥(lp (fun _ : ι ↦ ℂ) 2)
variable {ι : Type*}

theorem square (x : Seq ι) : HasSum (fun i ↦ ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  simpa using lp.hasSum_norm (by norm_num : 0 < (2:ENNReal).toReal) x

theorem finite (x : Seq ι) (s : Finset ι) : ∑ i ∈ s, ‖x i‖^2 ≤ ‖x‖^2 := by
  simpa using lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2:ENNReal).toReal) x s

theorem norm_le {x : Seq ι} {R : ℝ} (pos : 0 ≤ R)
    (bound : ∀ s : Finset ι, ∑ i ∈ s, ‖x i‖^2 ≤ R^2) : ‖x‖ ≤ R := by
  apply lp.norm_le_of_forall_sum_le (by norm_num) pos
  simpa using bound

def truncate (x : Space ι) (n : ℕ) : Domain ι :=
  let v : Wave ι := fun m ↦ if Finsupp.degree m ≤ n then x m else 0
  let h : Memℓp v 2 := Memℓp.mono (memℓp_norm_iff.mpr (lp.memℓp x)) (by
    intro m
    change ‖if Finsupp.degree m ≤ n then x m else 0‖ ≤ ‖x m‖
    split <;> simp)
  have cut : CurrentFinite.Cut n v := fun m hm ↦ ite_eq_right (not_le.mpr hm)
  ⟨⟨v,h⟩,CurrentFinite.words cut h⟩

theorem coord (x : Space ι) (n : ℕ) (m : Occ ι) :
    (truncate x n).1 m = if Finsupp.degree m ≤ n then x m else 0 := rfl

theorem contract (x : Space ι) (n : ℕ) : ‖truncate x n‖ ≤ ‖x‖ := by
  change ‖(truncate x n).1‖ ≤ ‖x‖
  refine norm_le (norm_nonneg _) fun s ↦ le_trans ?_ (finite x s)
  apply Finset.sum_le_sum
  intro m _
  rw [coord]
  split <;> simp

theorem partial_degree (m : Occ ι) (s : Finset ι) : ∑ i ∈ s, m i ≤ Finsupp.degree m := by
  have eq : Finsupp.degree m = ∑ i ∈ s ∪ m.support, m i :=
    m.sum_of_support_subset Finset.subset_union_right (fun _ r ↦ r) (fun _ _ ↦ rfl)
  rw [eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (by intros; omega)

theorem number (x : Domain ι) (i : ι) :
    HasSum (fun m ↦ (m i : ℝ) * ‖x.1 m‖^2) (‖A i x‖^2) := by
  have inj : Function.Injective (fun m ↦ m + unit i) := fun _ _ h ↦ add_right_cancel h
  have zero : ∀ m ∉ range (fun n ↦ n + unit i), (m i : ℝ) * ‖x.1 m‖^2 = 0 := by
    intro m hm
    have hz : m i = 0 := by
      by_contra h
      exact hm ⟨m - unit i, tsub_add_cancel_of_le ((atMode i m).mpr (Nat.pos_of_ne_zero h))⟩
    simp [hz]
  apply (inj.hasSum_iff zero).mp
  have h : HasSum (fun m ↦ ‖down i x.1 m‖^2) (‖A i x‖^2) := square (A i x).1
  simpa only [Function.comp_def, down_apply, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity : 0 ≤ (_:ℕ) + (1:ℝ)),
    increment, Nat.cast_add, Nat.cast_one] using h

theorem summable (x : Space ι) (n : ℕ) :
    Summable fun i ↦ ‖A i (truncate x n)‖^2 := by
  apply summable_of_sum_le (c := (n : ℝ) * ‖x‖^2) (fun _ ↦ sq_nonneg _)
  intro s
  apply hasSum_le _ (hasSum_sum (s := s) (fun i _ ↦ number (truncate x n) i))
    ((square x).mul_left (n : ℝ))
  intro m
  rw [← Finset.sum_mul, coord]
  split
  · rename_i h
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast (partial_degree m s).trans h
  · simp [mul_nonneg]

/-- At fixed particle cutoff the annihilation sum converges absolutely
in the ambient Hilbert norm. -/
theorem annihilation (x : Space ι) (n : ℕ) (u : Seq ι) :
    Summable fun i ↦ conj (u i) • (A i (truncate x n)).1 := by
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
    ((square u).summable.add (summable x n))
  intro i
  rw [norm_smul, RCLike.norm_conj]
  change ‖u i‖ * ‖A i (truncate x n)‖ ≤ ‖u i‖^2 + ‖A i (truncate x n)‖^2
  nlinarith [sq_nonneg (‖u i‖ - ‖A i (truncate x n)‖)]

end
end AreaAlgebra.CurrentTruncation
