import AreaAlgebra.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The exact one-parent rigidity result

We work with the real energy space. The input about wave evolution is
orthogonality after propagation on the orthogonal complement of invisible data.
The operator representing the child excess is assumed symmetric and positive.
No vanishing or locality of its range is assumed.
-/

namespace AreaAlgebra.Rigidity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A zero-cost direction pairs to zero with every input. -/
theorem nullDirection (G : H →ₗ[ℝ] H)
    (symm : ∀ x y, inner ℝ (G x) y = inner ℝ (G y) x)
    (pos : ∀ x, 0 ≤ inner ℝ (G x) x)
    (x z : H) (hz : inner ℝ (G z) z = 0) : inner ℝ (G x) z = 0 := by
  by_contra hn
  let t := -(inner ℝ (G x) x + 1) / (2 * inner ℝ (G x) z)
  have he : t * (2 * inner ℝ (G x) z) = -(inner ℝ (G x) x + 1) :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hn)
  have hp := pos (x + t • z)
  rw [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_right,
      real_inner_smul_left, inner_add_right, real_inner_smul_right, hz, symm z x] at hp
  linarith only [he, hp]

/-- The budget supplies both child locality and the child time-even test.
Monotonicity is required only on the parent time-even data. The integer m
is a propagation lag, not a number of parent comparisons. -/
theorem oneParentBudget (G : H →ₗ[ℝ] H) (P parentExcess parentSurplus : H → ℝ)
    (child parent : H → H) (invisible : H → Prop) (m : ℕ)
    (symm : ∀ x y, inner ℝ (G x) y = inner ℝ (G y) x)
    (pos : ∀ x, 0 ≤ inner ℝ (G x) x)
    (budget : ∀ x, inner ℝ (G x) x ≤ P x)
    (localP : ∀ z, invisible z → P z = 0)
    (evenP : ∀ y, P (y + child y) = 0)
    (parentBudget : ∀ x, parentExcess x ≤ parentSurplus x)
    (evenParent : ∀ y, parentSurplus (y + parent y) = 0)
    (compatible : ∀ y, inner ℝ (G (y + parent y)) (y + parent y) ≤
      parentExcess (y + parent y))
    (huygens : ∀ v, (∀ z, invisible z → inner ℝ v z = 0) →
      inner ℝ v ((parent ∘ child)^[m] v) = 0) :
    G = 0 := by
  apply LinearMap.ext
  intro x
  have vanish (z : H) (hz : P z = 0) : inner ℝ (G x) z = 0 :=
    nullDirection G symm pos x z (le_antisymm ((budget z).trans_eq hz) (pos z))
  apply Geometry.oneParent (G x) child parent m
  · exact fun y ↦ vanish _ (evenP y)
  · intro y
    apply nullDirection G symm pos
    exact le_antisymm (((compatible y).trans (parentBudget _)).trans_eq (evenParent y)) (pos _)
  · exact huygens (G x) fun z h ↦ vanish z (localP z h)

end AreaAlgebra.Rigidity
