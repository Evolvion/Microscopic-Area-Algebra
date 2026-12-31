import AreaAlgebra.CurrentPacket
import AreaAlgebra.CurrentParticle
import AreaAlgebra.CurrentFinite

/-!
# Projection on the concrete bosonic space over positive momentum

The one-particle space, action, packet, common ambient mode domain,
vacuum, creation, annihilation and totality of creation words are
constructed. What remains is to identify the stress net and its
compressed field on this space. The pair wave function is arbitrary
and need not be a finite sum of simple products.
-/

open Filter Topology Set
open scoped Classical
namespace AreaAlgebra.CurrentModel
open CurrentFock CurrentParticle CurrentMomentum CurrentPacket CurrentTests
noncomputable section

variable {ι : Type*} (b : HilbertBasis ι ℂ Particle)

theorem one_coord (v : Particle) (i : ι) :
    one b v (unit i) = b.repr v i := by
  rw [b.repr_apply_apply, ← (one b).inner_map_map, one_basis, CurrentBoson.single,
    basis, lp.inner_single_left]
  simp

theorem one_support (v : Particle) (m : Occ ι) (h : one b v m ≠ 0) : m ∈ range unit := by
  by_contra hn
  let W := (one b).toContinuousLinearMap
  let y := embed ι (state m)
  have he : W.adjoint y = 0 := by
    apply b.repr.injective
    rw [map_zero]
    apply lp.ext
    funext i
    have ne : unit i ≠ m := fun e ↦ hn ⟨i,e⟩
    rw [b.repr_apply_apply, W.adjoint_inner_right]
    change inner ℂ (one b (b i)) (embed ι (state m)) = 0
    rw [one_basis, CurrentBoson.single, (embed ι).inner_map_map, CurrentBoson.orthogonal,
      ite_eq_right ne]
  have z : inner ℂ y (one b v) = 0 := by
    rw [← inner_conj_symm]
    change starRingEnd ℂ (inner ℂ (W v) y) = 0
    rw [← W.adjoint_inner_right, he, inner_zero_right, map_zero]
  unfold y at z
  rw [basis, lp.inner_single_left] at z
  exact h (by simpa using z)

def Pair (a : Space ι) : Prop := ∀ m, a m ≠ 0 → ∃ i j, m = unit j + unit i

theorem no_single {a : Space ι} (ha : Pair a) (i : ι) : a (unit i) = 0 := by
  by_contra hn
  obtain ⟨u,v,e⟩ := ha _ hn
  have contra := congrArg Finsupp.degree e
  simp [unit] at contra

theorem support {x : CurrentFock.Domain ι} {a : Space ι} {v : Particle} (ha : Pair a)
    (hv : v ≠ 0) (split : x.1 = a + one b v) : Signal x := by
  constructor
  · intro m hm
    rw [split, lp.coeFn_add, Pi.add_apply] at hm
    by_cases h : a m = 0
    · rw [h, zero_add] at hm
      exact Or.inl (one_support b v m hm)
    · exact Or.inr (ha m h)
  · by_contra! h
    apply hv
    apply b.repr.injective
    rw [map_zero]
    apply lp.ext
    funext i
    have hi := h i
    rw [split, lp.coeFn_add, Pi.add_apply, no_single ha, zero_add, one_coord] at hi
    exact hi

variable {H K S T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {i : H →ₗᵢ[ℂ] K} {j : K →ₗᵢ[ℂ] Space ι}
  {Y : Line →ₗ[ℝ] Module.End ℂ H} {Ω : H}
  {e : CurrentDirect.Local Y Ω i j S T}

/-- The affine action of the ambient and stress representations is only
used through the two intertwining identities. -/
structure Symmetry (b : HilbertBasis ι ℂ Particle) (j : K →ₗᵢ[ℂ] Space ι) where
  V : Change → Space ι ≃ₗᵢ[ℂ] Space ι
  W : Change → K ≃ₗᵢ[ℂ] K
  particle : ∀ s x, one b (action s x) = V s (one b x)
  sector : ∀ s x, j (W s x) = V s (j x)

def Symmetry.affine {b : HilbertBasis ι ℂ Particle} (u : Symmetry b j) :
    CurrentLemma.Affine j (one b) Change :=
  ⟨action, u.V, u.W, u.particle, u.sector, includeWave, fun x ↦ x.2, acts⟩

/-- Identify the concrete mode coordinates with the smooth current.
The compression is required only on the indicated common domain. -/
structure Identification (e : CurrentDirect.Local Y Ω i j S T) where
  test : ι → SchwartzMap ℝ ℂ
  vacuum : j (i Ω) = embed ι (state 0)
  smooth : ∀ x, j (i x) ∈ core ι
  create : ∀ f x, CurrentLemma.P j (embed ι (C f ⟨j (i x),smooth x⟩)) =
    j (i (CurrentModes.smear e.J (test f) x))

def Identification.inclusion (m : Identification e) : H →ₗᵢ[ℂ] CurrentFock.Domain ι where
  toLinearMap := (j.comp i).toLinearMap.codRestrict (core ι) m.smooth
  norm_map' x := (j.comp i).norm_map x

def free (m : Identification e) : CurrentDirect.Free e (one b) ι (CurrentFock.Domain ι) where
  q := CurrentBoson.field ι
  k := m.inclusion
  r := embed ι
  test := m.test
  common := (embed ι).injective m.vacuum
  embed _ := rfl
  one f := ⟨b f, one_basis b f⟩
  create := m.create

/-- Differentiating a vector curve in a closed sector keeps its derivative
in that sector. No regularity of an operator product is involved. -/
theorem derivative_fixed {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (P : B →L[ℂ] B) {v : ℝ → B} {x : B}
    (fixed : ∀ s, P (v s) = v s) (hd : HasDerivAt v x 0) : P x = x := by
  have h := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  have hv : (P.restrictScalars ℝ) ∘ v = v := funext fixed
  rw [hv] at h
  exact h.unique hd

/-- A single uncompressed stress derivative. The complex scalar covers
both the physical normalization and the phase of the tangent. -/
structure Tangent (b : HilbertBasis ι ℂ Particle) (j : K →ₗᵢ[ℂ] Space ι) where
  f : Line
  nonzero : f ≠ 0
  z : ℂ
  signal : z ≠ 0
  a : Space ι
  pair : Pair a
  orbit : ℝ → Space ι
  fixed : ∀ s, CurrentLemma.P j (orbit s) = orbit s
  derivative : HasDerivAt orbit (a + one b (z • current (d f))) 0

/-- The derivative is tested as an ambient vector. It need not be
in the smooth domain of the compressed field. -/
theorem witness (h : Tangent b j) :
    CurrentDirect.Witness (CurrentBoson.field ι) (embed ι) j := by
  let v := h.z • current (d h.f)
  let x := h.a + one b v
  have cut : CurrentFinite.Cut 2 (⇑x) := by
    intro m hm
    have za : h.a m = 0 := by
      by_contra hn
      obtain ⟨i,k,rfl⟩ := h.pair m hn
      simp [unit] at hm
    have zb : one b v m = 0 := by
      by_contra hn
      obtain ⟨i,rfl⟩ := one_support b v m hn
      simp [unit] at hm
    simp [x,za,zb]
  let t : CurrentFock.Domain ι := ⟨x, CurrentFinite.words cut (lp.memℓp x)⟩
  have sig : Signal t := support b h.pair (smul_ne_zero h.signal (signal h.f h.nonzero)) rfl
  exact CurrentParticle.witness sig (derivative_fixed _ h.fixed h.derivative)

/-- The norm assertion in the paper for the explicit vacuum wave packet. -/
theorem compression (u : Symmetry b j) (m : Identification e) (h : Tangent b j)
    (f : Line) : CurrentLemma.P j (one b (current f)) = one b (current f) :=
  CurrentDirect.projection (free b m) u.affine (witness b h) _

/-- The stress projection is the identity on the complete occupation
space. Density of free words is proved in CurrentBoson.total. -/
theorem cyclic (u : Symmetry b j) (m : Identification e) (h : Tangent b j) :
    CurrentLemma.P j = 1 :=
  CurrentDirect.cyclic (free b m) u.affine (witness b h) (CurrentBoson.total ι)

end
end AreaAlgebra.CurrentModel
