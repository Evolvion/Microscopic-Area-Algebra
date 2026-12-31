import AreaAlgebra.CurrentSector

/-!
# Cyclicity from the normalized compression

After the one-particle norm is known, the same inclusion identifies
all finite creation words. Tracking all successive annihilations at
once avoids any core assertion about the orbit of the vacuum.
-/

open Set
namespace AreaAlgebra.CurrentWords
open CurrentTransfer CurrentSector

variable {F H D B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]
  {p : Field F H} {q : Field F D} {k : H →ₗᵢ[ℂ] D} {x : H} {y : D}

/-- The first label is annihilated first. -/
def lower (p : Field F H) : List F → Module.End ℂ H
  | [] => LinearMap.id
  | f :: w => (lower p w).comp (p.A f)

/-- Include the empty word, which identifies the vectors themselves. -/
def Agree (p : Field F H) (q : Field F D) (k : H →ₗᵢ[ℂ] D) (x : H) (y : D) : Prop :=
  ∀ w, k (lower p w x) = lower q w y

theorem Agree.base (h : Agree p q k x y) : k x = y := h []

theorem Agree.remove (h : Agree p q k x y) (f : F) : Agree p q k (p.A f x) (q.A f y) :=
  fun w ↦ h (f :: w)

theorem vacuum (c : Compression p q k 1) : Agree p q k p.Ω q.Ω := by
  rintro (_|⟨f,w⟩)
  · exact c.common
  · simp only [lower, LinearMap.comp_apply, p.vac, q.vac, map_zero]

theorem normIdentity (p : Field F H) (f : F) (x : H) :
    inner ℂ (p.C f x) (p.C f x) = inner ℂ (p.A f x) (p.A f x) +
      inner ℂ (p.C f p.Ω) (p.C f p.Ω) * inner ℂ x x := by
  have adj : CurrentCCR.Adj (p.C f) (p.A f) := p.adj f
  rw [p.adj, p.ccr, inner_add_right, inner_smul_right, ← adj.flip]

/-- At level one, projection costs no norm on the next creation
if both the vector and its annihilation already agree. -/
theorem create (c : Compression p q k 1) (h : Agree p q k x y) (f : F) :
    k (p.C f x) = q.C f y := by
  have eq : inner ℂ (q.C f y) (q.C f y) = inner ℂ (p.C f x) (p.C f x) := by
    rw [normIdentity, normIdentity p, ← (h.remove f).base, k.inner_map_map,
      ← h.base, k.inner_map_map, c.two]
  have mixed : inner ℂ (q.C f y) (k (p.C f x)) = inner ℂ (p.C f x) (p.C f x) := by
    rw [← h.base, c.create, Complex.ofReal_one, one_mul]
  have other : inner ℂ (k (p.C f x)) (q.C f y) = inner ℂ (p.C f x) (p.C f x) := by
    rw [← inner_conj_symm, mixed, inner_conj_symm]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left, inner_sub_right, inner_sub_right, k.inner_map_map, eq, mixed, other,
    sub_self]

/-- Commute one annihilator through the newly inserted creator. The
shorter string acts on both the created term and the scalar contraction. -/
theorem Agree.insert (h : Agree p q k x y) (c : Compression p q k 1) (f : F) :
    Agree p q k (p.C f x) (q.C f y) := by
  intro w
  induction w generalizing x y with
  | nil => exact create c h f
  | cons g w ih =>
    simp only [lower, LinearMap.comp_apply, p.ccr, q.ccr, map_add, map_smul,
      ih (h.remove g), h w, c.two]

def word (p : Field F H) : List F → H
  | [] => p.Ω
  | f :: w => p.C f (word p w)

theorem words (c : Compression p q k 1) (w : List F) :
    Agree p q k (word p w) (word q w) := by
  induction w with
  | nil => exact vacuum c
  | cons f w ih => exact ih.insert c f

/-- Only free creation words are required to be total. -/
theorem cyclic (c : Compression p q k 1) (r : D →ₗᵢ[ℂ] B) (P : B →L[ℂ] B)
    (fixed : ∀ x, P (r (k x)) = r (k x))
    (total : Dense (↑(Submodule.span ℂ (range fun w ↦ r (word q w))) : Set B)) :
    P = 1 := by
  let W := LinearMap.ker (P.toLinearMap - LinearMap.id)
  have mem : ∀ z, z ∈ W ↔ P z = z := fun z ↦ sub_eq_zero
  have sub : Submodule.span ℂ (range fun w ↦ r (word q w)) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    apply (mem (r (word q w))).mpr
    rw [← (words c w).base]
    exact fixed _
  ext z
  exact closure_minimal (fun _ hx ↦ (mem _).mp (sub hx))
    (isClosed_eq P.continuous continuous_id) (total z)

end AreaAlgebra.CurrentWords
