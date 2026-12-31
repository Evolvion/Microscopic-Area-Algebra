import AreaAlgebra.CurrentTranslation

/-!
# Smooth translation vectors and the graph topology

The graph of the derivative controls the form norm. The difference
quotient of a smooth orbit converges in that graph, since the derivative
is again a smooth orbit. No assumption on a number-operator domain
enters this argument.
-/

open Filter Topology
open scoped ContDiff
namespace AreaAlgebra.CurrentSmooth
noncomputable section

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]

structure Flow (B : Type*) [NormedAddCommGroup B] [InnerProductSpace ℂ B] where
  U : ℝ → B ≃ₗᵢ[ℂ] B
  zero : ∀ x, U 0 x = x
  add : ∀ t s x, U (t+s) x = U t (U s x)
  continuous : ∀ x, Continuous (fun t ↦ U t x)

variable (a : Flow B)

def smooth : Submodule ℂ B where
  carrier := {x | ContDiff ℝ ∞ fun t ↦ a.U t x}
  zero_mem' := by
    change ContDiff ℝ ∞ fun t ↦ a.U t 0
    simp only [map_zero]
    exact contDiff_const
  add_mem' := by
    intro x y hx hy
    change ContDiff ℝ ∞ fun t ↦ a.U t (x+y)
    simp only [map_add]
    exact ContDiff.add hx hy
  smul_mem' := by
    intro c x hx
    change ContDiff ℝ ∞ fun t ↦ a.U t (c • x)
    simp only [map_smul]
    exact ContDiff.const_smul c hx

theorem regular (x : smooth a) : ContDiff ℝ ∞ (fun t ↦ a.U t x.1) := x.2

theorem at_zero (x : smooth a) :
    HasDerivAt (fun t ↦ a.U t x.1) (deriv (fun t ↦ a.U t x.1) 0) 0 :=
  ((contDiff_infty_iff_deriv.mp (regular a x)).1 0).hasDerivAt

theorem along {x v : B} (hd : HasDerivAt (fun t ↦ a.U t x) v 0) (t : ℝ) :
    HasDerivAt (fun r ↦ a.U r x) (a.U t v) t := by
  let V := (a.U t).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have he := V.hasFDerivAt.comp_hasDerivAt 0 hd
  have eq : V ∘ (fun r ↦ a.U r x) = fun r ↦ a.U (t+r) x :=
    funext fun r ↦ (a.add t r x).symm
  rw [eq] at he
  have z : HasDerivAt (fun r ↦ a.U (t+r) x) (a.U t v) (t + -t) := by
    rw [add_neg_cancel]
    exact he
  simpa only [show ∀ x : ℝ, t + (x + -t) = x from fun x ↦ by ring]
    using z.comp_add_const t (-t)

def speed : Module.End ℂ (smooth a) where
  toFun x := ⟨deriv (fun t ↦ a.U t x.1) 0, by
    change ContDiff ℝ ∞ (fun t ↦ a.U t _)
    have h := (contDiff_infty_iff_deriv.mp (regular a x)).2
    have e : deriv (fun t ↦ a.U t x.1) = fun t ↦ a.U t (deriv (fun t ↦ a.U t x.1) 0) :=
      funext fun t ↦ (along a (at_zero a x) t).deriv
    rwa [e] at h⟩
  map_add' x y := by
    apply Subtype.ext
    have hz := ((at_zero a x).add (at_zero a y)).deriv
    change deriv (fun t ↦ a.U t (x.1 + y.1)) 0 = _
    simp only [map_add]
    exact hz
  map_smul' c x := by
    apply Subtype.ext
    change deriv (fun t ↦ a.U t (c • x.1)) 0 = _
    simp only [map_smul]
    exact ((at_zero a x).const_smul c).deriv

def move (t : ℝ) : smooth a →ₗᵢ[ℂ] smooth a where
  toLinearMap := ((a.U t).toLinearMap.comp (smooth a).subtype).codRestrict (smooth a)
    (fun x ↦ by
      change ContDiff ℝ ∞ (fun r ↦ a.U r (a.U t x.1))
      simp_rw [← a.add]
      exact (regular a x).comp (contDiff_id.add contDiff_const))
  norm_map' x := (a.U t).norm_map x.1

theorem commute (x : smooth a) (t : ℝ) : speed a (move a t x) = move a t (speed a x) := by
  apply Subtype.ext
  have h := along a (at_zero a x) t
  have d : HasDerivAt (fun r ↦ a.U r x.1) (a.U t (speed a x).1) (0+t) := by
    rw [zero_add]
    exact h
  have z := d.comp_add_const 0 t
  simp_rw [a.add] at z
  exact z.deriv

def slope (x : smooth a) (t : ℝ) : smooth a := t⁻¹ • (move a t x - x)

theorem slope_limit (x : smooth a) :
    Tendsto (slope a x) (𝓝[≠] 0) (𝓝 (speed a x)) := by
  apply (smooth a).subtypeₗᵢ.isEmbedding.isInducing.tendsto_nhds_iff.mpr
  have h := hasDerivAt_iff_tendsto_slope_zero.mp (at_zero a x)
  simp only [zero_add, a.zero] at h
  exact h

theorem slope_graph (x : smooth a) :
    Tendsto (fun t ↦ speed a (slope a x t)) (𝓝[≠] 0) (𝓝 (speed a (speed a x))) := by
  have h (t : ℝ) : speed a (slope a x t) = slope a (speed a x) t := by
    unfold slope
    rw [← Complex.coe_smul, map_smul, map_sub, commute, Complex.coe_smul]
  simp_rw [h]
  exact slope_limit _ _

theorem moving (x : smooth a) :
    Tendsto (fun t ↦ move a t x) (𝓝[≠] 0) (𝓝 x) := by
  apply (smooth a).subtypeₗᵢ.isEmbedding.isInducing.tendsto_nhds_iff.mpr
  have h := (a.continuous x.1).continuousWithinAt (x := 0) (s := {0}ᶜ)
  rw [ContinuousWithinAt, a.zero] at h
  exact h

theorem expectation (x : smooth a) :
    HasDerivAt (fun t ↦ (inner ℂ x.1 (a.U t x.1)).im)
      (inner ℂ x.1 (speed a x).1).im 0 := by
  have h := (hasDerivAt_const (0:ℝ) x.1).inner ℂ (at_zero a x)
  rw [inner_zero_left, add_zero] at h
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h

end
end AreaAlgebra.CurrentSmooth
