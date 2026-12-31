import AreaAlgebra.OrbitDomain
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Tactic.Module

/-!
# An affiliated inverse Cayley transform

Given the completed Cayley unitary in a concrete von Neumann algebra,
construct the possibly unbounded operator, prove equality to its adjoint
and prove invariance of its graph under the commutant. The comparison
of nonzero deficiency projections in a type III factor is a written input.
-/

open Complex
namespace AreaAlgebra.OrbitCayley

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (V : H ≃ₗᵢ[ℂ] H)

/-- The graph equation before ruling out a vertical vector. -/
def relation : Submodule ℂ (H × H) where
  carrier := {p | V (p.2 + I • p.1) = p.2 - I • p.1}
  zero_mem' := by simp
  add_mem' := by
    rintro ⟨x,y⟩ ⟨a,b⟩ h k
    change V (y + I • x) = y - I • x at h
    change V (b + I • a) = b - I • a at k
    change V (y + b + I • (x + a)) = y + b - I • (x + a)
    rw [smul_add, add_add_add_comm, map_add, h, k]
    abel
  smul_mem' := by
    rintro c ⟨x,y⟩ h
    change V (y + I • x) = y - I • x at h
    change V (c • y + I • c • x) = c • y - I • c • x
    rw [smul_comm I c, ← smul_add, map_smul, h, smul_sub]

/-- Difference of two inner products in Cayley coordinates. -/
theorem boundary (a b x y : H) :
    inner ℂ (b + I • a) (y + I • x) - inner ℂ (b - I • a) (y - I • x) =
      2 * I * (inner ℂ b x - inner ℂ a y) := by
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, conj_I]
  ring

/-- The positive Cayley coordinate ranges over all vectors up to 2i. -/
theorem fullCoordinate (z : H) :
    ∃ a b, (a,b) ∈ relation V ∧ b + I • a = (2 * I) • z := by
  refine ⟨z - V z, I • (z + V z), ?_, by module⟩
  change V (I • (z + V z) + I • (z - V z)) = I • (z + V z) - I • (z - V z)
  rw [show I • (z + V z) + I • (z - V z) = (2 * I) • z by module, map_smul]
  module

/-- Equality as linear relations, even before proving the relation
is single valued. Surjectivity of V is used for maximality. -/
theorem adjointRelation : (relation V).adjoint = relation V := by
  ext ⟨x,y⟩
  rw [Submodule.mem_adjoint_iff]
  change (∀ a b, (a,b) ∈ relation V → inner ℂ b x - inner ℂ a y = 0) ↔
    V (y + I • x) = y - I • x
  constructor
  · intro h
    let d := V (y + I • x) - (y - I • x)
    obtain ⟨a,b,hab,he⟩ := fullCoordinate V (V.symm d)
    change V (b + I • a) = b - I • a at hab
    have hz : inner ℂ (V (b + I • a)) d = 0 := by
      unfold d
      rw [inner_sub_right, V.inner_map_map, hab, boundary, h a b hab, mul_zero]
    rw [he, map_smul, V.apply_symm_apply, inner_smul_left] at hz
    have hn : (starRingEnd ℂ) (2 * I) ≠ 0 := by simp
    exact sub_eq_zero.mp (inner_self_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn))
  · intro h a b hab
    change V (b + I • a) = b - I • a at hab
    have he := V.inner_map_map (b + I • a) (y + I • x)
    rw [hab, h] at he
    have hz := boundary a b x y
    rw [he, sub_self] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left (by simp)

variable [CompleteSpace H]

/-- Produce an actual densely defined self-adjoint partial linear map.
The starting graph may be specified on any dense set D. -/
theorem realization {M : VonNeumannAlgebra H}
    (inside : V.toLinearIsometry.toContinuousLinearMap ∈ M)
    {D : Set H} (dense : Dense D) (s : H → H)
    (covers : ∀ x ∈ D, V (s x + I • x) = s x - I • x) :
    ∃ X : H →ₗ.[ℂ] H, IsSelfAdjoint X ∧ (∀ x ∈ D, (x, s x) ∈ X.graph) ∧
      ∀ B ∈ M.commutant, ∀ x y, (x,y) ∈ X.graph → (B x, B y) ∈ X.graph := by
  have vertical : ∀ p ∈ relation V, p.1 = 0 → p.2 = 0 := by
    rintro ⟨x,y⟩ hp (hx : x = 0)
    change V (y + I • x) = y - I • x at hp
    rw [hx, smul_zero, add_zero, sub_zero] at hp
    exact OrbitDomain.noFixed V dense (fun x hx ↦ ⟨s x,covers x hx⟩) hp
  let X := (relation V).toLinearPMap
  have hg : X.graph = relation V := Submodule.toLinearPMap_graph_eq _ vertical
  have extendsD : ∀ x ∈ D, (x, s x) ∈ X.graph := by
    rw [hg]
    exact covers
  have hd : Dense (X.domain : Set H) := dense.mono fun x hx ↦
    LinearPMap.mem_domain_iff.mpr ⟨s x, extendsD x hx⟩
  refine ⟨X, ?_, extendsD, ?_⟩
  · rw [LinearPMap.isSelfAdjoint_def]
    apply LinearPMap.eq_of_eq_graph
    rw [LinearPMap.adjoint_graph_eq_graph_adjoint hd, hg, adjointRelation]
  · rw [hg]
    intro B hB x y hxy
    have comm (z : H) : V (B z) = B (V z) :=
      DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hB _ inside) z
    change V (y + I • x) = y - I • x at hxy
    change V (B y + I • B x) = B y - I • B x
    rw [← map_smul, ← map_add, comm, hxy, map_sub, map_smul]

/-- Two partial isometries whose initial projections and final
projections respectively partition unity have a unitary sum. -/
theorem complete {R W : H →L[ℂ] H}
    (r : R * star R * R = R) (w : W * star W * W = W)
    (initial : star W * W = 1 - star R * R)
    (final : W * star W = 1 - R * star R) :
    R + W ∈ unitary (H →L[ℂ] H) := by
  have rs : star R * R * star R = star R := by
    simpa only [star_mul, star_star, ← mul_assoc] using congrArg star r
  have ws : star W * W * star W = star W := by
    simpa only [star_mul, star_star, ← mul_assoc] using congrArg star w
  have e : R * (star W * W) = 0 := by
    rw [initial, mul_sub, mul_one, ← mul_assoc, r, sub_self]
  have f : star R * (W * star W) = 0 := by
    rw [final, mul_sub, mul_one, ← mul_assoc, rs, sub_self]
  have a : R * star W = 0 :=
    calc
      _ = R * (star W * W * star W) := by rw [ws]
      _ = 0 := by rw [← mul_assoc, e, zero_mul]
  have b : star R * W = 0 :=
    calc
      _ = star R * (W * star W * W) := by rw [w]
      _ = 0 := by rw [← mul_assoc, f, zero_mul]
  have c : W * star R = 0 := by simpa using congrArg star a
  have d : star W * R = 0 := by simpa using congrArg star b
  rw [Unitary.mem_iff]
  simp only [star_add, add_mul, mul_add, a, b, c, d, zero_add, add_zero,
    initial, final, add_sub_cancel, and_self]

/-- The extension follows from comparison of the two defect projections.
R is the Cayley partial isometry extended by zero on the initial defect.
W implements the equivalence in the same algebra. -/
theorem extension {M : VonNeumannAlgebra H} {R W : H →L[ℂ] H}
    (insideR : R ∈ M) (insideW : W ∈ M)
    (r : R * star R * R = R) (w : W * star W * W = W)
    (initial : star W * W = 1 - star R * R)
    (final : W * star W = 1 - R * star R)
    {D : Set H} (dense : Dense D) (s : H → H)
    (support : ∀ x ∈ D, (star R * R) (s x + I • x) = s x + I • x)
    (cayley : ∀ x ∈ D, R (s x + I • x) = s x - I • x) :
    ∃ X : H →ₗ.[ℂ] H, IsSelfAdjoint X ∧ (∀ x ∈ D, (x, s x) ∈ X.graph) ∧
      ∀ B ∈ M.commutant, ∀ x y, (x,y) ∈ X.graph → (B x, B y) ∈ X.graph := by
  let u : unitary (H →L[ℂ] H) := ⟨R + W, complete r w initial final⟩
  refine realization (Unitary.linearIsometryEquiv u) (M := M)
    (add_mem insideR insideW) dense s ?_
  intro x hx
  let z := s x + I • x
  have hz : (star W * W) z = 0 := by
    rw [initial, sub_apply, support x hx]
    exact sub_self _
  have hw : W z = 0 := by
    have h := DFunLike.congr_fun w z
    rw [mul_assoc, mul_apply_eq_comp, hz, map_zero] at h
    exact h.symm
  change (R + W) z = s x - I • x
  rw [add_apply, hw, add_zero]
  exact cayley x hx

omit [CompleteSpace H] in
/-- Reflection exchanges the two defect projections. Its involution and
its value at zero suffice to show that they vanish simultaneously. -/
theorem exchange {P Q : H →L[ℂ] H} (θ : H → H)
    (invol : Function.Involutive θ) (zero : θ 0 = 0)
    (swap : ∀ x, Q (θ x) = θ (P x)) : P = 0 ↔ Q = 0 := by
  constructor
  · intro h
    ext x
    have hx := swap (θ x)
    rw [invol, h, zero_apply, zero] at hx
    exact hx
  · intro h
    ext x
    apply invol.injective
    rw [← swap, h, zero_apply, zero_apply, zero]

/-- In the nonzero case the only comparison input is equivalence of
nonzero projections. The zero case uses the zero partial isometry. -/
theorem reflectedExtension {M : VonNeumannAlgebra H} {R : H →L[ℂ] H}
    (compare : ∀ P Q : H →L[ℂ] H, P ∈ M → Q ∈ M →
      IsStarProjection P → IsStarProjection Q → P ≠ 0 → Q ≠ 0 →
      ∃ W ∈ M, W * star W * W = W ∧ star W * W = P ∧ W * star W = Q)
    (inside : R ∈ M) (r : R * star R * R = R)
    (θ : H → H) (invol : Function.Involutive θ) (zero : θ 0 = 0)
    (swap : ∀ x, (1 - R * star R) (θ x) = θ ((1 - star R * R) x))
    {D : Set H} (dense : Dense D) (s : H → H)
    (support : ∀ x ∈ D, (star R * R) (s x + I • x) = s x + I • x)
    (cayley : ∀ x ∈ D, R (s x + I • x) = s x - I • x) :
    ∃ X : H →ₗ.[ℂ] H, IsSelfAdjoint X ∧ (∀ x ∈ D, (x, s x) ∈ X.graph) ∧
      ∀ B ∈ M.commutant, ∀ x y, (x,y) ∈ X.graph → (B x, B y) ∈ X.graph := by
  have hp : IsStarProjection (star R * R) := by
    rw [isStarProjection_iff']
    exact ⟨by rw [mul_assoc, ← mul_assoc R, r], by simp⟩
  have hq : IsStarProjection (R * star R) := by
    rw [isStarProjection_iff']
    exact ⟨by rw [← mul_assoc, r], by simp⟩
  have hz := exchange θ invol zero swap
  by_cases h : 1 - star R * R = 0
  · exact extension inside (zero_mem M) r (by simp) (by simp [h])
      (by simp [hz.mp h]) dense s support cayley
  · have h₁ : 1 - star R * R ∈ M := sub_mem (one_mem M) (mul_mem (star_mem inside) inside)
    have h₂ : 1 - R * star R ∈ M := sub_mem (one_mem M) (mul_mem inside (star_mem inside))
    obtain ⟨W,hw,w,hp',hq'⟩ := compare _ _ h₁ h₂ hp.one_sub hq.one_sub h (mt hz.mpr h)
    exact extension inside hw r w hp' hq' dense s support cayley

omit [CompleteSpace H] in
/-- The extended graph fixes its Cayley unitary. If the defect is
nonzero, opposite signs of the comparison isometry give distinct graphs. -/
theorem graphInjective {U : H ≃ₗᵢ[ℂ] H} (same : relation V = relation U) : V = U := by
  ext z
  obtain ⟨a,b,h,hz⟩ := fullCoordinate V z
  have k := same ▸ h
  change V (b + I • a) = b - I • a at h
  change U (b + I • a) = b - I • a at k
  have he := h.trans k.symm
  rw [hz, map_smul, map_smul] at he
  exact (smul_right_injective H (by simp : (2:ℂ)*I ≠ 0)) he

end AreaAlgebra.OrbitCayley
