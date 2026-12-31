import AreaAlgebra.CurrentPhysical

/-!
# From stress cyclicity to the interval dual

The restricted and ambient algebras are on different spaces at the
start. Only after the projection theorem do we transport commutation
back to the ambient representation. The ambient stress generators
are exactly the lifts used in the proof of locality.
-/

open Filter Topology Set
namespace AreaAlgebra.CurrentDual
open CurrentFock CurrentMomentum CurrentTests CurrentModel CurrentNet CurrentWeyl
open CurrentInvariant CurrentQuadrature CurrentImplementation CurrentPhysical
open CurrentLemma (P)
noncomputable section

variable {B K S T : Type*}
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem transport {j : K →ₗᵢ[ℂ] B} (full : P j = 1) (X Y : B →L[ℂ] B)
    (comm : compress j X * compress j Y = compress j Y * compress j X) : X * Y = Y * X := by
  have id (x : B) : j (j.toContinuousLinearMap.adjoint x) = x := DFunLike.congr_fun full x
  ext x
  have h := congrArg j (DFunLike.congr_fun comm (j.toContinuousLinearMap.adjoint x))
  change j (j.toContinuousLinearMap.adjoint (X (j (j.toContinuousLinearMap.adjoint
    (Y (j (j.toContinuousLinearMap.adjoint x))))))) =
      j (j.toContinuousLinearMap.adjoint (Y (j (j.toContinuousLinearMap.adjoint
        (X (j (j.toContinuousLinearMap.adjoint x))))))) at h
  simp only [id] at h
  exact h

def generated (X : Set (B →L[ℂ] B)) := centralizer (centralizer X)

theorem half {j : K →ₗᵢ[ℂ] B} (full : P j = 1)
    (H : HalfLine j S) (O : HalfLine j T) (dual : O.alg.commutant = H.alg)
    (A Ao : VonNeumannAlgebra B) (ha : Ao.commutant = A)
    (inc : range H.ambient ⊆ ↑A) (opp : range O.ambient ⊆ ↑Ao) :
    generated (range H.ambient) = ↑A := by
  apply Subset.antisymm
  · exact (centralizer_subset (centralizer_subset inc)).trans
      A.centralizer_centralizer.subset
  · intro X hX
    rw [← ha] at hX
    have xi := O.mem (W := X) (fun s ↦
      VonNeumannAlgebra.mem_commutant_iff.mp hX _ (opp (mem_range_self s)))
    rw [dual] at xi
    apply mem_centralizer_iff.mpr
    intro Y hY
    have yi := H.mem (W := Y) (fun s ↦ mem_centralizer_iff.mp hY _ (mem_range_self s))
    exact transport full Y X (VonNeumannAlgebra.mem_commutant_iff.mp yi _ xi).symm

variable {ι : Type*} {b : Basis ι} {j : K →ₗᵢ[ℂ] Space ι} {u : Affine b j}
  {k : Kinetic b.b u.flow} {w : Weyl u k}
  (l : Lines w.action S T) (s : Stress b j)

def localWeyl (w : Weyl u k) (U : Set ℝ) : Set (Space ι →L[ℂ] Space ι) :=
  {X | ∃ (f : Line), tsupport f ⊆ U ∧ ∃ t, X = w.action.W f t}

/-- The current half-lines and the current algebra of the exterior
arc. The last two properties are strong additivity at infinity and
circle duality for a bounded interval. -/
structure Current (w : Weyl u k) where
  L : ℝ → VonNeumannAlgebra (Space ι)
  R : ℝ → VonNeumannAlgebra (Space ι)
  I : ℝ → ℝ → VonNeumannAlgebra (Space ι)
  exterior : ℝ → ℝ → VonNeumannAlgebra (Space ι)
  left : ∀ c, generated (localWeyl w (Iio c)) = ↑(L c)
  right : ∀ c, generated (localWeyl w (Ioi c)) = ↑(R c)
  dual : ∀ c, (R c).commutant = L c
  join : ∀ a b, a < b → generated ((L a : Set (Space ι →L[ℂ] Space ι)) ∪ ↑(R b)) = ↑(exterior a b)
  complement : ∀ a b, a < b → (exterior a b).commutant = I a b

variable (A : Current w)

theorem inclusion (c : ℝ) :
    range (l.L c).ambient ⊆ ↑(A.L c) ∧ range (l.R c).ambient ⊆ ↑(A.R c) := by
  have rev : (A.L c).commutant = A.R c := by rw [← A.dual, VonNeumannAlgebra.commutant_commutant]
  constructor
  · rw [← A.dual, VonNeumannAlgebra.coe_commutant, ← A.right, generated,
      centralizer_centralizer_centralizer]
    rintro X ⟨r,rfl⟩
    apply mem_centralizer_iff.mpr
    rintro Y ⟨f,hf,t,rfl⟩
    exact (l.right c f hf r t).eq.symm
  · rw [← rev, VonNeumannAlgebra.coe_commutant, ← A.left, generated,
      centralizer_centralizer_centralizer]
    rintro X ⟨r,rfl⟩
    apply mem_centralizer_iff.mpr
    rintro Y ⟨f,hf,t,rfl⟩
    exact (l.left c f hf r t).eq.symm

include s

theorem halfLines (c : ℝ) :
    generated (range (l.L c).ambient) = ↑(A.L c) ∧
    generated (range (l.R c).ambient) = ↑(A.R c) := by
  obtain ⟨left,right⟩ := inclusion l A c
  have h := cyclic l s
  exact ⟨half h _ _ (l.dual c) _ _ (A.dual c) left right,
    half h _ _ (by rw [← l.dual, VonNeumannAlgebra.commutant_commutant]) _ _
      (by rw [← A.dual, VonNeumannAlgebra.commutant_commutant]) right left⟩

/-- Corollary 49 with the bounded interval algebra identified as a
set of operators on the original occupation space. -/
theorem lineDual (a b : ℝ) (ab : a < b) :
    centralizer (generated (range (l.L a).ambient) ∪ generated (range (l.R b).ambient)) =
      ↑(A.I a b) := by
  rw [(halfLines l s A a).1, (halfLines l s A b).2, ← A.complement a b ab,
    VonNeumannAlgebra.coe_commutant, ← A.join a b ab, generated,
    centralizer_centralizer_centralizer]

end
end AreaAlgebra.CurrentDual
