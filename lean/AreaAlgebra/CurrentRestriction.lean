import AreaAlgebra.CurrentLemma

/-!
# Restricting the real current to the stress domain

E is an invariant subspace of the full Hilbert space, with the inherited
norm. The domain in the sector is the inverse image of E under j. It
need not be complete. Only the closed sector K has a Hilbert adjoint.
-/

open Filter Topology Set
open scoped SchwartzMap
namespace AreaAlgebra.CurrentRestriction
open CurrentTests CurrentVacuum CurrentLemma
noncomputable section

variable {B K : Type*}
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def sector (j : K →ₗᵢ[ℂ] B) (E : Submodule ℂ B) := E.comap j.toLinearMap

def into (j : K →ₗᵢ[ℂ] B) (E : Submodule ℂ B) : sector j E →ₗᵢ[ℂ] E where
  toLinearMap := (j.comp (sector j E).subtypeₗᵢ).toLinearMap.codRestrict E (fun x ↦ x.2)
  norm_map' x := j.norm_map x.1

def Stable (j : K →ₗᵢ[ℂ] B) (E : Submodule ℂ B) : Prop := ∀ x : E, P j x.1 ∈ E

variable {j : K →ₗᵢ[ℂ] B} {E : Submodule ℂ B} (h : Stable j E)
  (J : 𝓢(ℝ,ℝ) →ₗ[ℝ] Module.End ℂ E) {Ω : E}

def Stable.project (h : Stable j E) : E →ₗ[ℂ] sector j E :=
  (j.toContinuousLinearMap.adjoint.toLinearMap.comp E.subtype).codRestrict (sector j E) h

def Stable.cut (h : Stable j E) : Module.End ℂ E := (into j E).toLinearMap.comp h.project

theorem Stable.value (x : E) : (h.cut x).1 = P j x.1 := rfl

theorem Stable.fixed (x : sector j E) : h.cut (into j E x) = into j E x :=
  Subtype.ext (onSector j x.1)

theorem Stable.contract (x : E) : ‖h.project x‖ ≤ ‖x‖ := by
  have b : ‖j.toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact j.norm_toContinuousLinearMap_le
  have e := j.toContinuousLinearMap.adjoint.le_of_opNorm_le b x.1
  rw [one_mul] at e
  exact e

def Stable.field (h : Stable j E) (J : 𝓢(ℝ,ℝ) →ₗ[ℝ] Module.End ℂ E) :
    𝓢(ℝ,ℝ) →ₗ[ℝ] Module.End ℂ (sector j E) where
  toFun f := (h.project.comp (J f)).comp (into j E).toLinearMap
  map_add' f g := by
    ext x
    simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply]
  map_smul' c f := by
    apply LinearMap.ext
    intro x
    simp only [map_smul, LinearMap.smul_apply, LinearMap.comp_apply, RingHom.id_apply,
      ← Complex.coe_smul]

def localTest : Line →ₗ[ℝ] 𝓢(ℝ,ℝ) where
  toFun := CurrentModes.embed
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

def compact {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (F : 𝓢(ℝ,ℝ) →ₗ[ℝ] Module.End ℂ H) : Line →ₗ[ℝ] Module.End ℂ H := F.comp localTest

theorem Stable.smear (f : 𝓢(ℝ,ℂ)) (x : sector j E) :
    CurrentModes.smear (h.field J) f x =
      h.project (CurrentModes.smear J f (into j E x)) := by
  simp only [CurrentModes.smear, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  rfl

theorem Stable.bound (bound : CurrentModes.FourierBound J) :
    CurrentModes.FourierBound (h.field J) := by
  intro v
  obtain ⟨A,B,hv⟩ := bound (into j E v)
  exact ⟨A,B,fun f ↦ (h.contract _).trans (hv f)⟩

def Stable.restrict (V : E →ₗᵢ[ℂ] E) (comm : ∀ x, h.cut (V x) = V (h.cut x)) :
    sector j E →ₗᵢ[ℂ] sector j E where
  toLinearMap := (h.project.comp V.toLinearMap).comp (into j E).toLinearMap
  norm_map' x := by
    rw [← (into j E).norm_map]
    change ‖h.cut (V (into j E x))‖ = ‖x‖
    rw [comm, h.fixed, V.norm_map, (into j E).norm_map]

theorem Stable.include_restrict (V : E →ₗᵢ[ℂ] E) (comm : ∀ x, h.cut (V x) = V (h.cut x))
    (x : sector j E) : into j E (h.restrict V comm x) = V (into j E x) := by
  change h.cut (V (into j E x)) = _
  rw [comm, h.fixed]

theorem Stable.covariant (V : E →ₗᵢ[ℂ] E) (comm : ∀ x, h.cut (V x) = V (h.cut x))
    (f g : Line) (cov : ∀ x, V (compact J f x) = compact J g (V x)) (x : sector j E) :
    h.restrict V comm (compact (h.field J) f x) =
    compact (h.field J) g (h.restrict V comm x) := by
  apply (into j E).injective
  rw [h.include_restrict]
  change V (h.cut (compact J f (into j E x))) =
    h.cut (compact J g (into j E (h.restrict V comm x)))
  rw [← comm, cov, h.include_restrict]

variable {J} (m : Motion (compact J) Ω) (base : h.cut Ω = Ω)
  (tr : ∀ t x, h.cut (m.T t x) = m.T t (h.cut x))
  (sc : ∀ n x, h.cut (m.S n x) = m.S n (h.cut x))

def Stable.motion (base : h.cut Ω = Ω) (tr : ∀ t x, h.cut (m.T t x) = m.T t (h.cut x))
    (sc : ∀ n x, h.cut (m.S n x) = m.S n (h.cut x)) :
    Motion (compact (h.field J)) (h.project Ω) where
  T t := h.restrict (m.T t) (tr t)
  S n := h.restrict (m.S n) (sc n)
  atZero x := (into j E).injective ((h.include_restrict _ _ _).trans (m.atZero _))
  cont x := by
    apply (into j E).isEmbedding.isInducing.continuous_iff.mpr
    simp only [Function.comp_def, h.include_restrict]
    exact m.cont _
  base t := by
    apply (into j E).injective
    rw [h.include_restrict, show into j E (h.project Ω) = Ω from base, m.base]
  rest n := by
    apply (into j E).injective
    rw [h.include_restrict, show into j E (h.project Ω) = Ω from base, m.rest]
  shift t f := h.covariant J _ (tr t) _ _ (m.shift t f)
  shrink n f := h.covariant J _ (sc n) _ _ (m.shrink n f)

def Stable.graph (base : h.cut Ω = Ω) (g : CurrentEnergy.Graph (compact J) Ω)
    (le : ∀ x, g.M (h.cut x) ≤ g.M x) :
    CurrentEnergy.Graph (compact (h.field J)) (h.project Ω) where
  M x := g.M (into j E x)
  κ := g.κ
  nonneg := g.nonneg
  ground := (congrArg g.M base).trans g.ground
  field f v := by
    have b := g.field f (into j E v)
    rw [(into j E).norm_map] at b
    exact (h.contract _).trans b
  excited f := by
    change g.M (h.cut (compact J f (into j E (h.project Ω)))) ≤ _
    rw [show into j E (h.project Ω) = Ω from base]
    exact (le _).trans (g.excited f)

end
end AreaAlgebra.CurrentRestriction
