import AreaAlgebra.Rows
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Attainment and the zero-defect criterion

For linear tangent maps a, b and h the input is just the joint budget.
All conditions on the common row are imposed for every tangent. Contractivity
is stated in primal form and converted to the adjoint estimate internally.
-/

open scoped InnerProduct

namespace AreaAlgebra.Defect

variable {X A B C : Type*} [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [NormedAddCommGroup C] [InnerProductSpace ℝ C]

/-- Joint admissibility for the defect minimization, in primal form. -/
def Feasible (a : X →ₗ[ℝ] A) (b : X →ₗ[ℝ] B) (h : X →ₗ[ℝ] C)
    (L : A →L[ℝ] C) (W : B →L[ℝ] C) : Prop :=
  (∀ x, L (a x) + W (b x) = h x) ∧
  ∀ u v, ‖L u + W v‖^2 ≤ ‖u‖^2 + ‖v‖^2

/-- Test the primal inequality on the two adjoint components. -/
theorem adjointBound [CompleteSpace A] [CompleteSpace B] [CompleteSpace C]
    (L : A →L[ℝ] C) (W : B →L[ℝ] C)
    (row : ∀ u v, ‖L u + W v‖^2 ≤ ‖u‖^2 + ‖v‖^2) (y : C) :
    ‖(L†) y‖^2 + ‖(W†) y‖^2 ≤ ‖y‖^2 := by
  let z := L ((L†) y) + W ((W†) y)
  have he : inner ℝ y z = ‖(L†) y‖^2 + ‖(W†) y‖^2 := by
    unfold z
    rw [inner_add_right, ← ContinuousLinearMap.adjoint_inner_left L,
        ← ContinuousLinearMap.adjoint_inner_left W, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]
  have hx : ‖z‖^2 ≤ ‖(L†) y‖^2 + ‖(W†) y‖^2 := row _ _
  nlinarith only [he, hx, real_inner_le_norm y z, sq_nonneg (‖y‖ - ‖z‖)]

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
variable (a : X →ₗ[ℝ] A) (b : X →ₗ[ℝ] B) (h : X →ₗ[ℝ] C)

/-- Extend the rule from the attained pairs to the Hilbert direct sum. -/
theorem feasible_of_budget (budget : ∀ x, ‖h x‖^2 ≤ ‖a x‖^2 + ‖b x‖^2) :
    ∃ L W, Feasible a b h L W := by
  let E := (WithLp.prodContinuousLinearEquiv 2 ℝ A B).symm
  let p := E.toLinearEquiv.toLinearMap.comp (a.prod b)
  have hp (x : X) : ‖h x‖ ≤ ‖p x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact budget x
  obtain ⟨F, hF, hf⟩ := (Rows.monotone_iff p h).mp hp
  let T := F.comp E.toContinuousLinearMap
  let L := T.comp (ContinuousLinearMap.inl ℝ A B)
  let W := T.comp (ContinuousLinearMap.inr ℝ A B)
  have split (u : A) (v : B) : L u + W v = F (E (u,v)) := by
    change T (u,0) + T (0,v) = T (u,v)
    rw [← map_add]
    simp
  refine ⟨L, W, fun x ↦ (split _ _).trans (hf x), fun u v ↦ ?_⟩
  rw [split]
  have step : ‖F (E (u,v))‖ ≤ ‖E (u,v)‖ :=
    (F.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hF)
  have hh := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr step
  rw [WithLp.prod_norm_sq_eq_of_L2] at hh
  exact hh

variable [FiniteDimensional ℝ C]

/-- The compact set of rows has a minimizer for the first block norm. -/
theorem minimum (budget : ∀ x, ‖h x‖^2 ≤ ‖a x‖^2 + ‖b x‖^2) :
    ∃ L W, Feasible a b h L W ∧ ∀ L' W', Feasible a b h L' W' → ‖L‖ ≤ ‖L'‖ := by
  let S := {p : (A →L[ℝ] C) × (B →L[ℝ] C) | Feasible a b h p.1 p.2}
  have closed : IsClosed S := by
    have eq : S =
        (⋂ x, {p : (A →L[ℝ] C) × (B →L[ℝ] C) | p.1 (a x) + p.2 (b x) = h x}) ∩
        (⋂ u, ⋂ v, {p : (A →L[ℝ] C) × (B →L[ℝ] C) |
          ‖p.1 u + p.2 v‖^2 ≤ ‖u‖^2 + ‖v‖^2}) := by
      ext p
      simp only [S, Set.mem_ofPred_eq, Feasible, Set.mem_inter_iff, Set.mem_iInter]
    rw [eq]
    exact (isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) continuous_const)
  have bounded : S ⊆ Metric.closedBall 0 1 := by
    rintro ⟨L,W⟩ hp
    have r := hp.2
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    constructor
    · apply L.opNorm_le_bound zero_le_one
      intro u
      rw [one_mul]
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simpa using r u 0
    · apply W.opNorm_le_bound zero_le_one
      intro v
      rw [one_mul]
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simpa using r 0 v
  obtain ⟨L,W,hw⟩ := feasible_of_budget a b h budget
  obtain ⟨p,hp,hmin⟩ := ((isCompact_closedBall 0 1).of_isClosed_subset closed bounded).exists_isMinOn
    ⟨(L,W),hw⟩ continuous_fst.norm.continuousOn
  exact ⟨p.1, p.2, hp, fun L' W' hw' ↦ hmin (a := (L',W')) hw'⟩


/-- The transfer minimum in Hilbert-space variables. The *same*
minimum works for every input, including invisible directions. -/
theorem minimumTransfer (budget : ∀ x, ‖h x‖^2 ≤ ‖a x‖^2 + ‖b x‖^2) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧
      (∃ L W, Feasible a b h L W ∧ ‖L‖ = δ) ∧
      (∀ L W, Feasible a b h L W → δ ≤ ‖L‖) ∧
      (∀ x, ∃ t : ℝ, 0 ≤ t ∧ t ≤ δ ∧ t ≤ 1 ∧
        ‖h x‖ ≤ t * ‖a x‖ + Real.sqrt (1-t^2) * ‖b x‖ ∧
        t * ‖a x‖ + Real.sqrt (1-t^2) * ‖b x‖ ≤ δ * ‖a x‖ + ‖b x‖) ∧
      (∀ x, ‖h x‖^2 - ‖b x‖^2 ≤ δ * (‖a x‖^2 + ‖b x‖^2)) ∧
      ((∀ x, ‖h x‖^2 ≤ ‖b x‖^2) ↔ δ = 0) := by
  obtain ⟨L, W, hr, hmin⟩ := minimum a b h budget
  have adj := adjointBound L W hr.2
  have loss (x : X) : ‖h x‖^2 - ‖b x‖^2 ≤ ‖L‖ * (‖a x‖^2 + ‖b x‖^2) := by
    rw [← hr.1 x]
    exact Rows.linearLoss L W adj (a x) (b x)
  refine ⟨‖L‖, norm_nonneg _, ?_, ⟨L,W,hr,rfl⟩, hmin, ?_, loss, ?_⟩
  · apply L.opNorm_le_bound zero_le_one
    intro u
    rw [one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa using hr.2 u 0
  · intro x
    rw [← hr.1 x]
    exact Rows.transfer L W adj (a x) (b x)
  · constructor
    · intro hm
      obtain ⟨T, ht, he⟩ := (Rows.monotone_iff b h).mp fun x ↦
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hm x)
      have good : Feasible a b h 0 T := by
        refine ⟨fun x ↦ by simp [he], fun u v ↦ ?_⟩
        have hT := (T.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) ht)
        simpa only [zero_apply, zero_add] using
          ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hT).trans
            (le_add_of_nonneg_left (sq_nonneg ‖u‖))
      exact le_antisymm (by simpa using hmin 0 T good) (norm_nonneg _)
    · intro hz x
      have hh := loss x
      rw [hz, zero_mul] at hh
      exact sub_nonpos.mp hh

/-- The inverse bound for any admissible row. Its conclusion therefore also
holds for the attained minimum. No division at a vanishing budget occurs. -/
theorem inverse (L : A →L[ℝ] C) (W : B →L[ℝ] C)
    (row : Feasible a b h L W) (x : X) (s e q : ℝ)
    (hs : ‖a x‖^2 ≤ s) (he : ‖b x‖^2 ≤ e) (heq : e < q) (hq : q ≤ ‖h x‖^2) :
    q ≤ s + e ∧
    (Real.sqrt (s*q) - Real.sqrt (e*(s+e-q))) / (s+e) ≤ ‖L‖ := by
  obtain ⟨t, ht, hd, ht', hrow, _⟩ := Rows.transfer L W
    (adjointBound L W row.2) (a x) (b x)
  refine Transfer.inverseBudget ht hd (Real.sqrt_nonneg (1-t^2)) ?_
    (sq_nonneg _) hs (sq_nonneg _) he heq hq ?_
  · rw [Real.sq_sqrt (by nlinarith : 0 ≤ 1-t^2)]
    ring
  · rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq (norm_nonneg _), ← row.1 x]
    exact hrow

end AreaAlgebra.Defect
