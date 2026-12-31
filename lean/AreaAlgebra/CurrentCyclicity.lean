import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-!
# From a single current to the dual net

The fields are only used on an invariant subspace E of smooth vectors.
No continuity of an unbounded field on the ambient space is assumed.
The field identities, Fock totality, Haag duality and strong additivity
are inputs. The projection argument and the algebra inclusions are separate.
-/

open Set
namespace AreaAlgebra.CurrentCyclicity

variable {H F S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {P : H →L[ℂ] H} {Ω : H} {U : S → H →L[ℂ] H}
variable {J : F → H → H}

/-- Orthogonality to a set passes to its closed linear span. -/
theorem orthogonalSpan {v x : H} {D : Set H}
    (h : ∀ y ∈ D, inner ℂ v y = 0)
    (hx : x ∈ closure (↑(Submodule.span ℂ D) : Set H)) :
    inner ℂ v x = 0 := by
  have hc : IsClosed {y : H | inner ℂ v y = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  refine closure_minimal ?_ hc hx
  intro y hy
  change inner ℂ v y = 0
  change y ∈ Submodule.span ℂ D at hy
  induction hy using Submodule.span_induction with
  | mem u hu => exact h u hu
  | zero => simp
  | add u w _ _ hu hw => rw [inner_add_right, hu, hw, add_zero]
  | smul a u _ hu => rw [inner_smul_right, hu, mul_zero]

/-- Covariance on the vacuum transfers the one-current assertion to
each vector obtained by a product of compact stress unitaries. -/
theorem onOrbit (vac : P Ω = Ω) (one : ∀ f, P (J f Ω) = J f Ω)
    (reduce : ∀ s x, P (U s x) = U s (P x))
    (cov : ∀ s f, ∃ g a, J f (U s Ω) = U s (J g Ω + (a : ℂ) • Ω))
    (s : S) (f : F) : P (J f (U s Ω)) = J f (U s Ω) := by
  obtain ⟨g, a, h⟩ := cov s f
  rw [h, reduce, map_add, one, map_smul, vac]

/-- Test the possible leakage y = (1-P) j x first against the stress
orbit after applying j, then against j x. Both applications of symmetry
are on the common domain. No commutation of unbounded closures is used. -/
theorem preserve {E : Submodule ℂ H} {j : H → H} {D : Set H}
    (proj : ∀ x, P (P x) = P x) (symP : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y))
    (stableP : ∀ x ∈ E, P x ∈ E) (stable : ∀ x ∈ E, j x ∈ E)
    (sym : ∀ x ∈ E, ∀ y ∈ E, inner ℂ (j x) y = inner ℂ x (j y))
    (dom : D ⊆ E) (total : ∀ x, P x ∈ closure (↑(Submodule.span ℂ D) : Set H))
    (orbit : ∀ x ∈ D, P (j x) = j x)
    {x : H} (hx : x ∈ E) (fix : P x = x) : P (j x) = j x := by
  let y := j x - P (j x)
  have hy : y ∈ E := E.sub_mem (stable x hx) (stableP _ (stable x hx))
  have py : P y = 0 := by simp [y, proj]
  have orth : ∀ w, P w = w → inner ℂ y w = 0 := by
    intro w hw
    have h := symP y w
    rw [py, hw, inner_zero_left] at h
    exact h.symm
  have hD : ∀ w ∈ D, inner ℂ (j y) w = 0 := by
    intro w hw
    rw [sym y hy w (dom hw)]
    exact orth _ (orbit w hw)
  have h := orthogonalSpan hD (total x)
  rw [fix, sym y hy x hx] at h
  have hz : inner ℂ y y = 0 := by
    change inner ℂ y (j x - P (j x)) = 0
    rw [inner_sub_right, h, orth _ (proj _), sub_zero]
  exact (sub_eq_zero.mp (show j x - P (j x) = 0 from inner_self_eq_zero.mp hz)).symm

/-- A finite word of real current smearings, applied to the vacuum. -/
def word (j : F → H → H) (v : H) : List F → H
  | [] => v
  | f :: w => j f (word j v w)

/-- Totality of current words turns one-particle saturation into cyclicity
for the stress. The linear span is dense in the ambient Hilbert norm. -/
theorem cyclic {E : Submodule ℂ H}
    (proj : ∀ x, P (P x) = P x) (symP : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y))
    (stableP : ∀ x ∈ E, P x ∈ E) (stable : ∀ f x, x ∈ E → J f x ∈ E)
    (sym : ∀ f x, x ∈ E → ∀ y ∈ E, inner ℂ (J f x) y = inner ℂ x (J f y))
    (vacE : Ω ∈ E) (dom : ∀ s, U s Ω ∈ E)
    (total : ∀ x, P x ∈ closure (↑(Submodule.span ℂ (range fun s ↦ U s Ω)) : Set H))
    (vac : P Ω = Ω) (one : ∀ f, P (J f Ω) = J f Ω)
    (reduce : ∀ s x, P (U s x) = U s (P x))
    (cov : ∀ s f, ∃ g a, J f (U s Ω) = U s (J g Ω + (a : ℂ) • Ω))
    (fock : Dense (↑(Submodule.span ℂ (range (word J Ω))) : Set H)) :
    P = 1 := by
  have orbit : ∀ f x, x ∈ range (fun s ↦ U s Ω) → P (J f x) = J f x := by
    rintro f _ ⟨s,rfl⟩
    exact onOrbit vac one reduce cov s f
  have hd : range (fun s ↦ U s Ω) ⊆ E := by
    rintro _ ⟨s,rfl⟩
    exact dom s
  have hw (w : List F) : word J Ω w ∈ E ∧ P (word J Ω w) = word J Ω w := by
    induction w with
    | nil => exact ⟨vacE, vac⟩
    | cons f w ih =>
      exact ⟨stable f _ ih.1,
        preserve proj symP stableP (stable f) (sym f) hd total (orbit f) ih.1 ih.2⟩
  have hs : (↑(Submodule.span ℂ (range (word J Ω))) : Set H) ⊆ {x | P x = x} := by
    intro x hx
    change P x = x
    change x ∈ Submodule.span ℂ (range (word J Ω)) at hx
    induction hx using Submodule.span_induction with
    | mem u hu => obtain ⟨w,rfl⟩ := hu; exact (hw w).2
    | zero => exact map_zero P
    | add u v _ _ hu hv => rw [map_add, hu, hv]
    | smul a u _ hu => rw [map_smul, hu]
  ext x
  exact closure_minimal hs (isClosed_eq P.continuous continuous_id) (fock x)

variable [CompleteSpace H]

/-- On one Hilbert space, duality for opposite half-lines reverses
the second inclusion. -/
theorem halfLine {B A Bo Ao : VonNeumannAlgebra H}
    (here : B ≤ A) (opposite : Bo ≤ Ao)
    (stress : Bo.commutant = B) (current : Ao.commutant = A) :
    B = A := by
  refine le_antisymm here ?_
  rw [← current, ← stress]
  intro z hz
  exact VonNeumannAlgebra.mem_commutant_iff.mpr fun g hg ↦
    (VonNeumannAlgebra.mem_commutant_iff.mp hz) g (opposite hg)

/-- The line dual is the commutant of the union of the two exterior
half-lines. Strong additivity and circle duality supply the current
identification. The original bounded stress algebra never enters. -/
theorem lineDual {B₁ B₂ A₁ A₂ C Co : VonNeumannAlgebra H}
    (left : B₁ = A₁) (right : B₂ = A₂)
    (add : Set.centralizer (Set.centralizer ((A₁ : Set (H →L[ℂ] H)) ∪ ↑A₂)) = ↑Co)
    (dual : Co.commutant = C) :
    (↑B₁.commutant ∩ ↑B₂.commutant : Set (H →L[ℂ] H)) = ↑C := by
  rw [left, right, VonNeumannAlgebra.coe_commutant, VonNeumannAlgebra.coe_commutant,
    ← Set.centralizer_union, ← dual, VonNeumannAlgebra.coe_commutant, ← add,
    Set.centralizer_centralizer_centralizer]

end AreaAlgebra.CurrentCyclicity
