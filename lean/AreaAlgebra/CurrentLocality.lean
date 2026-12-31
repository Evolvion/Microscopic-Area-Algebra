import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# Local bilinear forms of first order

Use real tests and extend by complex linearity. Meshes, the bounds on
the localized tests, and approximation in the test topology are analytic
inputs. The cancellation argument uses only finite bilinear sums.
-/

open Filter Topology
namespace AreaAlgebra.CurrentLocality

variable {E H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

section Coordinate
variable [AddCommGroup E] [Module ℝ E]

/-- Difference obtained by moving the coordinate multiplier between slots. -/
noncomputable def move (X : Module.End ℝ E) (C : E →ₗ[ℝ] E →ₗ[ℝ] H) :
    E →ₗ[ℝ] E →ₗ[ℝ] H := (LinearMap.lcomp ℝ H X).comp C - C.comp X

variable (X : Module.End ℝ E) (C : E →ₗ[ℝ] E →ₗ[ℝ] H)

theorem evaluate (f g : E) : move X C f g = C f (X g) - C (X f) g := rfl

/-- A different origin can be used on each pair of meeting supports. -/
theorem center (a : ℝ) : move (X - a • 1) C = move X C := by
  ext f g
  simp only [evaluate, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    map_sub, map_smul]
  abel

theorem cell {f g : E} {b : ℝ} (a : ℝ)
    (bounds : let L := X - a • 1
              ‖C (L (L f)) g‖ ≤ b ∧ ‖C (L f) (L g)‖ ≤ b ∧ ‖C f (L (L g))‖ ≤ b) :
    ‖move X (move X C) f g‖ ≤ 4*b := by
  let L := X - a • 1
  have he : move X (move X C) = move L (move L C) := by
    unfold L
    rw [center, center]
  rw [he, evaluate, evaluate, evaluate]
  refine (norm_sub_le _ _).trans ?_
  have h := add_le_add (norm_sub_le (C f (L (L g))) (C (L f) (L g)))
    (norm_sub_le (C (L f) (L g)) (C (L (L f)) g))
  exact h.trans (by linarith only [bounds.1, bounds.2.1, bounds.2.2])

/-- Expand the two partitions, discard disjoint pairs, then use O(n)
overlaps with O(n⁻²) cost per pair. -/
theorem cancellation (f g : E) {M K : ℝ} (hK : 0 ≤ K)
    (mesh : ∀ n : ℕ, 0 < n →
      ∃ (I J : Finset ℕ) (u v : ℕ → E) (s : Finset (ℕ × ℕ)),
        (∑ i ∈ I, u i) = f ∧ (∑ j ∈ J, v j) = g ∧
        s ⊆ I ×ˢ J ∧ (s.card : ℝ) ≤ M*n ∧
        (∀ p ∈ I ×ˢ J, p ∉ s → move X (move X C) (u p.1) (v p.2) = 0) ∧
        (∀ p ∈ s, ∃ a : ℝ, let L := X - a • 1
                           let b := K/(n:ℝ)^2
                           ‖C (L (L (u p.1))) (v p.2)‖ ≤ b ∧
                           ‖C (L (u p.1)) (L (v p.2))‖ ≤ b ∧
                           ‖C (u p.1) (L (L (v p.2)))‖ ≤ b)) :
    move X (move X C) f g = 0 := by
  let T := move X (move X C)
  by_contra hn
  have hp : 0 < ‖T f g‖ := norm_pos_iff.mpr hn
  obtain ⟨n,hs⟩ := exists_nat_gt (max (4*M*K/‖T f g‖) 0)
  have hn' := (le_max_right _ _).trans_lt hs
  have hsmall := (le_max_left _ _).trans_lt hs
  obtain ⟨I,J,u,v,s,hf,hg,sub,card,disj,meet⟩ := mesh n (by exact_mod_cast hn')
  let F : ℕ × ℕ → H := fun p ↦ T (u p.1) (v p.2)
  have he : T f g = ∑ p ∈ s, F p := by
    rw [Finset.sum_subset sub (f := F) disj, Finset.sum_product, ← hf, ← hg]
    simp only [map_sum, LinearMap.sum_apply, F]
    rw [Finset.sum_comm]
  have hb : ∀ p ∈ s, ‖F p‖ ≤ 4*(K/(n:ℝ)^2) := by
    intro p h
    obtain ⟨a,ha⟩ := meet p h
    exact cell X C a ha
  have hle : ‖T f g‖ ≤ 4*M*K/n := by
    rw [he]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul s _ _ hb).trans ?_)
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right card (by positivity)).trans ?_
    apply le_of_eq
    field_simp
  exact (not_lt_of_ge hle) ((div_lt_iff₀ hn').mpr
    (by simpa only [mul_comm] using (div_lt_iff₀ hp).mp hsmall))

/-- Moving a coordinate is enough to move every one of its powers. -/
theorem powers (h : ∀ f g, C (X f) g = C f (X g)) (f g : E) (m : ℕ) :
    C ((X^m) f) g = C f ((X^m) g) := by
  induction m generalizing g with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, h, ih]
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ']

/-- The same polynomial sequence acts in either slot. Only convergence
of the two tested values is required. -/
theorem multiplier (h : ∀ f g, C (X f) g = C f (X g)) (f g u v : E)
    (a : ℕ → ℕ → ℝ) (s : ℕ → Finset ℕ)
    (left : Tendsto (fun n ↦ ∑ i ∈ s n, a n i • C ((X^i) f) g) atTop (𝓝 (C u g)))
    (right : Tendsto (fun n ↦ ∑ i ∈ s n, a n i • C f ((X^i) g)) atTop (𝓝 (C f v))) :
    C u g = C f v := by
  simp_rw [powers X C h] at left
  exact tendsto_nhds_unique left right

end Coordinate

section Products
variable [NonUnitalCommRing E]

omit [NormedAddCommGroup H] [NormedSpace ℝ H] in
/-- The chosen cutoff is one near the support. Locality identifies
cutoffs on the smaller support of the product. -/
theorem factor (B : E → E → H) (χ : E → E)
    (moveSmooth : ∀ a f g, B (a*f) g = B f (a*g))
    (cut : ∀ f, f * χ f = f) (same : ∀ f g, B (χ f) (f*g) = B (χ (f*g)) (f*g))
    (f g : E) : B f g = B (χ (f*g)) (f*g) := by
  have h := moveSmooth f (χ f) g
  rw [cut] at h
  exact h.trans (same f g)

/-- The differentiated coordinate contributes precisely two copies
of the product to the first difference. -/
theorem derivative (d X : E → E) (product : ∀ f, d (X f) = f + X (d f))
    (coord : ∀ f g, X f * g = f * X g) (f g : E) :
    (f * d (X g) - d f * X g) - (X f * d g - d (X f) * g) = f*g + f*g := by
  rw [product, product, mul_add, add_mul, coord, coord]
  abel

/-- A balanced alternating remainder is zero. A common cutoff suffices
even when the test algebra has no identity. -/
theorem remainder (R : E → E → H) (cut : ∀ f g : E, ∃ k : E, f*k = f ∧ g*k = g)
    (moveSmooth : ∀ a f g, R (a*f) g = R f (a*g))
    (alt : ∀ f g, R f g = - R g f) (f g : E) : R f g = 0 := by
  obtain ⟨k,hf,hg⟩ := cut f g
  have a := moveSmooth f k g
  have b := moveSmooth g k f
  rw [hf] at a
  rw [hg, mul_comm g f] at b
  have h : (2 : ℝ) • R f g = 0 := by
    rw [two_smul]
    exact (neg_eq_iff_add_eq_zero.mp ((alt g f).symm.trans (b.trans a.symm)))
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

end Products
end AreaAlgebra.CurrentLocality
