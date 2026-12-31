import AreaAlgebra.CurrentNet
import AreaAlgebra.CurrentInvariant

/-!
# From bounded covariance to the invariant current domain

Use the smooth vectors of the actual translation group. The projection
preserves this domain by commutation. The affine group law gives
dilation invariance. Bounded Weyl covariance and the energy identity
give field invariance by the graph calculation.
-/

open Filter Topology
open scoped SchwartzMap ContDiff
namespace AreaAlgebra.CurrentImplementation
open CurrentFock CurrentMomentum CurrentTests CurrentRestriction CurrentModel CurrentNet
open CurrentOperator CurrentInvariant CurrentSmooth CurrentQuadrature
noncomputable section

variable {ι K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {b : Basis ι} {j : K →ₗᵢ[ℂ] Space ι}

structure Affine (b : Basis ι) (j : K →ₗᵢ[ℂ] Space ι) where
  group : Symmetry b.b j
  vacuum : ∀ s, group.V s (embed ι (state 0)) = embed ι (state 0)
  zero : ∀ x, group.V (shift 0) x = x
  add : ∀ t r x, group.V (shift (t+r)) x = group.V (shift t) (group.V (shift r) x)
  continuous : ∀ x, Continuous (fun t ↦ group.V (shift t) x)
  rescale : ∀ s t x, group.V (shift t) (group.V s x) = group.V s (group.V (shift (t/s.a)) x)

variable (u : Affine b j)

def Affine.flow : Flow (Space ι) :=
  ⟨fun t ↦ u.group.V (shift t),u.zero,u.add,u.continuous⟩

def Affine.Ω : smooth u.flow :=
  ⟨embed ι (state 0),by
    change ContDiff ℝ ∞ fun t ↦ u.group.V (shift t) _
    simp only [u.vacuum]
    exact contDiff_const⟩

omit [CompleteSpace K] in
theorem Affine.preserve (s : Change) (x : smooth u.flow) : u.group.V s x.1 ∈ smooth u.flow := by
  change ContDiff ℝ ∞ fun t ↦ u.group.V (shift t) _
  simp_rw [u.rescale]
  let V := (u.group.V s).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  exact V.contDiff.comp ((regular u.flow x).comp (contDiff_id.div_const s.a))

theorem Affine.stable : Stable j (smooth u.flow) := by
  intro x
  change ContDiff ℝ ∞ fun t ↦ u.group.V (shift t) _
  have eq (t : ℝ) : u.group.V (shift t) (CurrentLemma.P j x.1) =
      CurrentLemma.P j (u.group.V (shift t) x.1) := (u.group.affine.reduce (shift t) x.1).symm
  simp_rw [eq]
  exact ((CurrentLemma.P j).restrictScalars ℝ).contDiff.comp (regular u.flow x)

structure Weyl (u : Affine b j) (k : Kinetic b.b u.flow) where
  W : 𝓢(ℝ,ℝ) → ℝ → Space ι →L[ℂ] Space ι
  inverse : ∀ f t, star (W f t) = W f (-t)
  derivative : ∀ f (x : smooth u.flow), HasDerivAt (fun t ↦ W f t x.1)
    (Complex.I • field k.energy f x) (0 : ℝ)
  translation : ∀ t f r y, u.flow.U t (W f r y) =
    W (CurrentTranslation.move t f) r (u.flow.U t y)
  scaling : ∀ n f r y, u.group.V (dilation n) (W (CurrentModes.embed f) r y) =
    W (CurrentModes.embed (raw n f)) r (u.group.V (dilation n) y)

variable {u} {k : Kinetic b.b u.flow} (w : Weyl u k)

include w in
omit [CompleteSpace K] in
theorem Weyl.covariant : Covariant k := by
  intro t f x
  let V := (u.flow.U t).toContinuousLinearEquiv.toContinuousLinearMap
  have hd := (V.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (w.derivative f x)
  have he : (V.restrictScalars ℝ) ∘ (fun r ↦ w.W f r x.1) =
      fun r ↦ w.W (CurrentTranslation.move t f) r (CurrentSmooth.move u.flow t x).1 :=
    funext (fun r ↦ w.translation t f r x.1)
  rw [he] at hd
  have eq := hd.unique (w.derivative _ _)
  change V (Complex.I • field k.energy f x) = _ at eq
  rw [map_smul] at eq
  exact smul_right_injective _ Complex.I_ne_zero eq

def Weyl.domain : Invariant b.b (smooth u.flow) :=
  CurrentInvariant.domain k w.covariant

def Weyl.action : Action b w.domain j u.Ω where
  group := u.group
  smooth := u.preserve
  vacuum := rfl
  invariant := u.vacuum
  identity := u.zero
  continuous := u.continuous
  W f := w.W (CurrentModes.embed f)
  inverse f := w.inverse _
  derivative f := w.derivative _
  translation t f r y := by
    have e := w.translation t (CurrentModes.embed f) r y
    rw [CurrentTranslation.compact] at e
    exact e
  scaling := w.scaling

omit [CompleteSpace K] in
theorem Weyl.translation_form : CurrentGraph.Translation w.domain w.action.motion := by
  intro x
  have hd := expectation u.flow x
  rw [← k.total, CurrentRemoval.Energy.squared] at hd
  exact hd

end
end AreaAlgebra.CurrentImplementation
