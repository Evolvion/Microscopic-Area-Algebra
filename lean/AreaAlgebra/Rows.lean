import AreaAlgebra.Transfer
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.FieldSimp

/-!
# A contractive row on real Hilbert spaces

The tangent metric and the construction of the three defect operators are
inputs. The bounds apply to any admissible row, including a minimizer.
-/

open scoped InnerProduct

namespace AreaAlgebra.Rows

variable {A B C : Type*}
  [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [NormedAddCommGroup C] [InnerProductSpace ℝ C]

section Hilbert

variable [CompleteSpace A] [CompleteSpace B] [CompleteSpace C]

/-- Pair the row with its normalized output. The first adjoint component
is bounded by the norm of the first operator. This includes zero output. -/
theorem transfer (L : A →L[ℝ] C) (W : B →L[ℝ] C)
    (row : ∀ y, ‖(L†) y‖^2 + ‖(W†) y‖^2 ≤ ‖y‖^2) (a : A) (b : B) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ ‖L‖ ∧ t ≤ 1 ∧
      ‖L a + W b‖ ≤ t * ‖a‖ + Real.sqrt (1-t^2) * ‖b‖ ∧
      t * ‖a‖ + Real.sqrt (1-t^2) * ‖b‖ ≤ ‖L‖ * ‖a‖ + ‖b‖ := by
  let h := L a + W b
  by_cases hh : h = 0
  · refine ⟨0, le_rfl, norm_nonneg _, zero_le_one, ?_, ?_⟩
    · change ‖h‖ ≤ _
      simp [hh]
    · simpa using add_le_add_left (mul_nonneg (norm_nonneg L) (norm_nonneg a)) ‖b‖
  let y := ‖h‖⁻¹ • h
  have hn := norm_pos_iff.mpr hh
  have hy : ‖y‖ = 1 := by
    rw [show y = ‖h‖⁻¹ • h from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have hi : inner ℝ y (L a + W b) = ‖h‖ := by
    change inner ℝ (‖h‖⁻¹ • h) h = _
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have he := row y
  rw [hy, one_pow] at he
  have hl : ‖(L†) y‖ ≤ ‖L‖ := by
    simpa only [hy, mul_one, LinearIsometryEquiv.norm_map] using (L†).le_opNorm y
  have ht : ‖(L†) y‖ ≤ 1 := by nlinarith only [he, sq_nonneg ‖(W†) y‖, norm_nonneg ((L†) y)]
  have hw : ‖(W†) y‖ ≤ Real.sqrt (1 - ‖(L†) y‖^2) :=
    Real.le_sqrt_of_sq_le (by linarith only [he])
  refine ⟨‖(L†) y‖, norm_nonneg _, hl, ht, ?_, ?_⟩
  · change ‖h‖ ≤ _
    rw [← hi, inner_add_right, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.adjoint_inner_left]
    exact add_le_add (real_inner_le_norm _ _) ((real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hw (norm_nonneg _)))
  · have hs : Real.sqrt (1 - ‖(L†) y‖^2) ≤ 1 :=
      (Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _)))
    exact add_le_add (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) hs)

/-- Linear loss in the defect, prior to minimization. -/
theorem linearLoss (L : A →L[ℝ] C) (W : B →L[ℝ] C)
    (row : ∀ y, ‖(L†) y‖^2 + ‖(W†) y‖^2 ≤ ‖y‖^2) (a : A) (b : B) :
    ‖L a + W b‖^2 - ‖b‖^2 ≤ ‖L‖ * (‖a‖^2 + ‖b‖^2) := by
  obtain ⟨t, ht, hd, ht', h, _⟩ := transfer L W row a b
  apply Transfer.excessBound ht hd _ (norm_nonneg _) h
  rw [Real.sq_sqrt (by nlinarith : 0 ≤ 1-t^2)]
  ring

end Hilbert

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- A monotone excess is equivalent to a contraction that ignores the
lost radiation. The factor is constructed on the attained range and is
zero on its orthogonal complement. -/
theorem monotone_iff [FiniteDimensional ℝ B] (b : X →ₗ[ℝ] B) (h : X →ₗ[ℝ] C) :
    (∀ x, ‖h x‖ ≤ ‖b x‖) ↔ (∃ W : B →L[ℝ] C, ‖W‖ ≤ 1 ∧ ∀ x, W (b x) = h x) := by
  constructor
  · intro hm
    let V := LinearMap.range b
    have lift (z : B) : ∃ x, b x = V.starProjection z :=
      V.starProjection_apply_mem z
    choose f hf using lift
    have same {x y : X} (e : b x = b y) : h x = h y := by
      have hh := hm (x-y)
      rw [map_sub, map_sub, e, sub_self, norm_zero] at hh
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
    let T : B →ₗ[ℝ] C :=
      { toFun := fun z ↦ h (f z)
        map_add' := by
          intro u v
          rw [← map_add]
          apply same
          rw [hf, map_add, map_add, hf, hf]
        map_smul' := by
          intro r u
          change h (f (r • u)) = r • h (f u)
          rw [← map_smul]
          apply same
          rw [hf, map_smul, map_smul, hf] }
    have bound (z : B) : ‖T z‖ ≤ 1 * ‖z‖ := by
      rw [one_mul]
      exact (hm (f z)).trans (by rw [hf]; exact V.norm_starProjection_apply_le z)
    refine ⟨T.mkContinuous 1 bound, (T.mkContinuous 1 bound).opNorm_le_bound
      zero_le_one bound, fun x ↦ ?_⟩
    apply same
    rw [hf]
    exact Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self b x)
  · rintro ⟨W, hw, hW⟩ x
    rw [← hW x]
    exact (W.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hw)

end AreaAlgebra.Rows
