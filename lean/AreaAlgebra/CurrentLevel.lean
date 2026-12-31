import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The level of the compressed current

The one-particle affine representation is assumed irreducible in the
sense of closed invariant subspaces. Continuous functional calculus
then forces the Gram operator of the projected embedding to be scalar.
A single nonzero stress pairing makes the scalar strictly positive.
-/

namespace AreaAlgebra.CurrentLevel

variable {G H S : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Irreducibility of a family of unitaries. In the application the
family consists of all translations and positive dilations. -/
def Irreducible (U : S → G ≃ₗᵢ[ℂ] G) : Prop :=
  ∀ W : Submodule ℂ G, IsClosed (W : Set G) →
    (∀ s x, x ∈ W → U s x ∈ W) → W = ⊥ ∨ W = ⊤

variable {U : S → G ≃ₗᵢ[ℂ] G}

/-- The kernel of a commuting operator is closed and invariant. It can
contain the range of a nonzero operator only if it is the entire space. -/
theorem zeroProduct {A B : G →L[ℂ] G} (irr : Irreducible U)
    (comm : ∀ s, Commute A (U s).toLinearIsometry.toContinuousLinearMap)
    (zero : A * B = 0) : A = 0 ∨ B = 0 := by
  have stable (s : S) (x : G) (hx : x ∈ A.ker) : U s x ∈ A.ker := by
    have eq : A (U s x) = U s (A x) := ContinuousLinearMap.ext_iff.mp (comm s).eq x
    change A x = 0 at hx
    change A (U s x) = 0
    rw [eq, hx, map_zero]
  rcases irr A.ker A.isClosed_ker stable with bot | top
  · right
    apply ContinuousLinearMap.ext
    intro x
    have hx : B x ∈ A.ker := ContinuousLinearMap.ext_iff.mp zero x
    rw [bot, Submodule.mem_bot] at hx
    exact hx
  · left
    apply ContinuousLinearMap.ext
    intro x
    have hx : x ∈ A.ker := by rw [top]; exact Submodule.mem_top
    exact hx

variable [CompleteSpace G]

/-- A spectral cut between two distinct points would produce nonzero
operators with zero product, using only continuous functions of T. -/
theorem oneSpectralValue {T : G →L[ℂ] G} (irr : Irreducible U)
    (comm : ∀ s, Commute T (U s).toLinearIsometry.toContinuousLinearMap)
    (self : IsSelfAdjoint T) : (spectrum ℝ T).Subsingleton := by
  have noGap (x y : ℝ) (hx : x ∈ spectrum ℝ T) (hy : y ∈ spectrum ℝ T) : ¬ x < y := by
    intro hxy
    let m := (x+y)/2
    let f : ℝ → ℝ := fun t ↦ max (m-t) 0
    let g : ℝ → ℝ := fun t ↦ max (t-m) 0
    have hf : ContinuousOn f (spectrum ℝ T) :=
      ((continuous_const.sub continuous_id).max continuous_const).continuousOn
    have hg : ContinuousOn g (spectrum ℝ T) :=
      ((continuous_id.sub continuous_const).max continuous_const).continuousOn
    have zero : cfc f T * cfc g T = 0 := by
      rw [← cfc_mul f g T hf hg, ← cfc_const_zero ℝ T]
      apply cfc_congr
      intro t _
      change f t * g t = 0
      rcases le_total t m with h | h
      · rw [show g t = 0 from max_eq_right (sub_nonpos.mpr h), mul_zero]
      · rw [show f t = 0 from max_eq_right (sub_nonpos.mpr h), zero_mul]
    rcases zeroProduct irr (fun s ↦ (comm s).cfc_real f) zero with h | h
    · have eq := eqOn_of_cfc_eq_cfc (h.trans (cfc_const_zero ℝ T).symm)
        hf continuousOn_const self hx
      have pos : 0 < f x := lt_max_of_lt_left (by unfold m; linarith)
      exact pos.ne' eq
    · have eq := eqOn_of_cfc_eq_cfc (h.trans (cfc_const_zero ℝ T).symm)
        hg continuousOn_const self hy
      have pos : 0 < g y := lt_max_of_lt_left (by unfold m; linarith)
      exact pos.ne' eq
  exact fun x hx y hy ↦ le_antisymm (le_of_not_gt (noGap y x hy hx))
    (le_of_not_gt (noGap x y hx hy))

/-- Self-adjoint Schur lemma, including the zero space. -/
theorem schur {T : G →L[ℂ] G} (irr : Irreducible U)
    (comm : ∀ s, Commute T (U s).toLinearIsometry.toContinuousLinearMap)
    (self : IsSelfAdjoint T) : ∃ η : ℝ, T = algebraMap ℝ (G →L[ℂ] G) η := by
  obtain ⟨η,hη⟩ : ∃ η : ℝ, ∀ x ∈ spectrum ℝ T, x = η := by
    rcases (oneSpectralValue irr comm self).eq_empty_or_singleton with hempty | ⟨η,hη⟩
    · exact ⟨0, by simp [hempty]⟩
    · exact ⟨η, by simp [hη]⟩
  refine ⟨η, (cfc_id ℝ T self).symm.trans ?_⟩
  exact (cfc_congr (show (spectrum ℝ T).EqOn id (fun _ ↦ η)
    from fun x hx ↦ hη x hx)).trans (cfc_const η T self)

/-- An orthogonal projection reducing the ambient action and the
equivariant embedding of the one-particle representation. -/
structure Action (S : Type*) (P : H →L[ℂ] H) (L : G →ₗᵢ[ℂ] H) where
  U : S → G ≃ₗᵢ[ℂ] G
  V : S → H ≃ₗᵢ[ℂ] H
  intertwine : ∀ s x, L (U s x) = V s (L x)
  reduce : ∀ s y, P (V s y) = V s (P y)
  proj : ∀ y, P (P y) = P y
  symP : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y)

/-- A nonzero stress pairing witnesses that compression is nontrivial. -/
structure Data (S : Type*) (P : H →L[ℂ] H) (L : G →ₗᵢ[ℂ] H) extends Action S P L where
  irr : Irreducible U
  witness : ∃ x v, P v = v ∧ inner ℂ (L x) v ≠ 0

variable [CompleteSpace H] {P : H →L[ℂ] H} {L : G →ₗᵢ[ℂ] H}

/-- The Gram operator of the projected embedding commutes with the
one-particle action. Its scalar is common to all test pairs. -/
theorem uniform (d : Action S P L) (irr : Irreducible d.U) : ∃ η : ℝ, ∀ x y,
    inner ℂ (P (L x)) (P (L y)) = (η : ℂ) * inner ℂ x y := by
  let A := P.comp L.toContinuousLinearMap
  let T := A.adjoint.comp A
  have self : IsSelfAdjoint T := by
    change star (A.adjoint.comp A) = A.adjoint.comp A
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  have pair (x y : G) : inner ℂ x (T y) = inner ℂ (P (L x)) (P (L y)) :=
    A.adjoint_inner_right x (A y)
  have comm (s : S) : Commute T (d.U s).toLinearIsometry.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro y
    change T (d.U s y) = d.U s (T y)
    apply ext_inner_left ℂ
    intro z
    obtain ⟨x,rfl⟩ := (d.U s).surjective z
    rw [pair, (d.U s).inner_map_map, pair, d.intertwine, d.intertwine, d.reduce, d.reduce,
      (d.V s).inner_map_map]
  obtain ⟨η,hη⟩ := schur irr comm self
  refine ⟨η, fun x y ↦ ?_⟩
  rw [← pair, hη, ContinuousLinearMap.algebraMap_apply, ← Complex.coe_smul, inner_smul_right]

/-- The nonzero pairing rules out level zero. The squared norm of the
discarded component gives the upper bound and equality case. -/
theorem level (d : Data S P L) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
    (∀ x y, inner ℂ (P (L x)) (P (L y)) = (η : ℂ) * inner ℂ x y) ∧
    (η = 1 → ∀ x, P (L x) = L x) := by
  obtain ⟨η,pair⟩ := uniform d.toAction d.irr
  have norm (x : G) : ‖P (L x)‖^2 = η * ‖x‖^2 := by
    apply Complex.ofReal_injective
    simpa [inner_self_eq_norm_sq_to_K, pow_two] using pair x x
  have loss (x : G) : ‖L x - P (L x)‖^2 = (1-η)*‖x‖^2 := by
    have h : inner ℂ (L x) (P (L x)) = inner ℂ (P (L x)) (P (L x)) := by
      rw [d.symP, d.proj]
    rw [norm_sub_sq (𝕜 := ℂ), h, ← InnerProductSpace.norm_sq_eq_re_inner,
      L.norm_map, norm]
    ring
  obtain ⟨x,v,hv,hpair⟩ := d.witness
  have hp : P (L x) ≠ 0 := by
    intro hz
    apply hpair
    have h := d.symP (L x) v
    rw [hz, hv, inner_zero_left] at h
    exact h.symm
  have hx : x ≠ 0 := fun h ↦ hp (by rw [h, map_zero, map_zero])
  have hx2 := pow_pos (norm_pos_iff.mpr hx) 2
  refine ⟨η, ?_, ?_, pair, ?_⟩
  · apply (mul_pos_iff_of_pos_right hx2).mp
    rw [← norm]
    exact pow_pos (norm_pos_iff.mpr hp) 2
  · apply (mul_le_mul_iff_left₀ hx2).mp
    linarith only [loss x, sq_nonneg ‖L x - P (L x)‖]
  · intro h y
    have h' := loss y
    rw [h, sub_self, zero_mul] at h'
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h'))).symm

end AreaAlgebra.CurrentLevel
