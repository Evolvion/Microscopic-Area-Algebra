import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A joint readout for arbitrary binary effects

The construction uses a sum of squares in a unital C*-algebra. There is
no dimension bound. Any state, restricted to self-adjoint elements, is
represented here by the corresponding real expectation functional.
The optimality witness on a qubit is in JointReadout.peakAttained.
-/

open Real

namespace AreaAlgebra.UniversalBinary

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

def Sign (X : A) : Prop := IsSelfAdjoint X ∧ 0 ≤ 1 - X*X

theorem signOfEffect {E : A} (h : 0 ≤ E) (h' : E ≤ 1) : Sign (E+E-1) := by
  have ht := IsSelfAdjoint.of_nonneg h
  have hc : Commute E (1-E) := (Commute.one_right E).sub_right (Commute.refl E)
  have he := hc.mul_nonneg h (sub_nonneg.mpr h')
  refine ⟨(ht.add ht).sub (IsSelfAdjoint.of_nonneg zero_le_one), ?_⟩
  apply (add_nonneg (add_nonneg he he) (add_nonneg he he)).trans_eq
  noncomm_ring

omit [StarOrderedRing A] in
theorem opposite {X : A} (h : Sign X) : Sign (-X) := by
  exact ⟨h.1.neg, by simpa only [neg_mul_neg] using h.2⟩

noncomputable def branch (X Y : A) :=
  (1/16 : ℝ) • ((√2 • (1:A)+X+Y)*(√2 • (1:A)+X+Y) + (1-X*X) + (1-Y*Y))

noncomputable def noisy (X : A) := (1/2 : ℝ) • (1:A) + (√2/4) • X

theorem branchPositive {X Y : A} (hx : Sign X) (hy : Sign Y) : 0 ≤ branch X Y := by
  have hs : IsSelfAdjoint (√2 • (1:A)) := by simp [isSelfAdjoint_iff, star_smul]
  exact smul_nonneg (by norm_num : (0:ℝ) ≤ 1/16)
    (add_nonneg (add_nonneg ((hs.add hx.1).add hy.1).mul_self_nonneg hx.2) hy.2)

omit [PartialOrder A] [StarOrderedRing A] in
theorem expand (X Y : A) :
    branch X Y = (1/4:ℝ) • (1:A) + (√2/8) • (X+Y) + (1/16:ℝ) • (X*Y+Y*X) := by
  simp only [branch, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
  rw [smul_add (√2 : ℝ), smul_add (√2 : ℝ), ← mul_smul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  module

omit [PartialOrder A] [StarOrderedRing A] in
theorem marginal (X Y : A) : branch X Y + branch X (-Y) = noisy X := by
  rw [expand, expand, noisy, neg_mul, mul_neg]
  module

omit [PartialOrder A] [StarOrderedRing A] in
theorem otherMarginal (X Y : A) : branch X Y + branch (-X) Y = noisy Y := by
  rw [expand, expand, noisy, neg_mul, mul_neg]
  module

omit [PartialOrder A] [StarOrderedRing A] in
theorem total (X Y : A) :
    branch X Y + branch X (-Y) + (branch (-X) Y + branch (-X) (-Y)) = 1 := by
  rw [marginal, marginal, noisy, noisy]
  module

/-- Uniform error in the probability of one outcome. -/
theorem probability (φ : A →ₗ[ℝ] ℝ) (hu : φ 1 = 1) (hp : ∀ a, 0 ≤ a → 0 ≤ φ a)
    {E : A} (h : 0 ≤ E) (h' : E ≤ 1) :
    |φ (noisy (E+E-1)) - φ E| ≤ (2-√2)/4 := by
  have hv := hp _ (sub_nonneg.mpr h')
  rw [map_sub, hu] at hv
  have he := hp _ h
  have hb : 0 ≤ 2-√2 := by
    rw [sub_nonneg, Real.sqrt_le_iff]
    norm_num
  rw [noisy, map_add, map_smul, map_smul, map_sub, map_add, hu, smul_eq_mul, smul_eq_mul]
  exact abs_le.mpr ⟨by linarith only [mul_nonneg hb hv], by linarith only [mul_nonneg hb he]⟩

/-- Four positive outcomes with total one, approximating both yes
probabilities to the qubit extremum on every positive unital state. -/
theorem joint {E F : A} (he : 0 ≤ E) (he' : E ≤ 1) (hf : 0 ≤ F) (hf' : F ≤ 1) :
    ∃ a b c d : A, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ a+b+(c+d) = 1 ∧
      ∀ φ : A →ₗ[ℝ] ℝ, φ 1 = 1 → (∀ x, 0 ≤ x → 0 ≤ φ x) →
        |φ (a+b) - φ E| ≤ (2-√2)/4 ∧ |φ (a+c) - φ F| ≤ (2-√2)/4 := by
  have hx := signOfEffect he he'
  have hy := signOfEffect hf hf'
  refine ⟨_,_,_,_,branchPositive hx hy, branchPositive hx (opposite hy),
    branchPositive (opposite hx) hy, branchPositive (opposite hx) (opposite hy), total _ _, ?_⟩
  intro φ hu hp
  rw [marginal,otherMarginal]
  exact ⟨probability φ hu hp he he', probability φ hu hp hf hf'⟩

end AreaAlgebra.UniversalBinary
