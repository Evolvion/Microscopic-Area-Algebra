import AreaAlgebra.CurrentQuadrature
import AreaAlgebra.CurrentModel

/-!
# Recovering the occupation operators from real fields

The occupation formula for a real test is a sum of the created
packet and the annihilated conjugate packet. Applied to the two real
parts of an actual positive-frequency basis test, it gives creation
and annihilation separately. Thus an invariant current domain lies in
the common occupation domain used in the proof of cyclicity.
-/

open Filter Set
open scoped FourierTransform ComplexConjugate SchwartzMap Classical
namespace AreaAlgebra.CurrentRealField
open CurrentFock CurrentQuadrature
noncomputable section

variable {ι : Type*} {E : Submodule ℂ (Space ι)}
  {J : 𝓢(ℝ,ℝ) →ₗ[ℝ] Module.End ℂ E} {d : Basis ι}

/-- The sum is unconditional at each occupation coordinate. -/
def Coordinates (d : Basis ι) (J : 𝓢(ℝ,ℝ) →ₗ[ℝ] Module.End ℂ E) : Prop :=
  ∀ (f : 𝓢(ℝ,ℝ)) (x : E) (m : Occ ι),
    let u := d.b.repr (realPacket f)
    HasSum (fun i ↦ u i * up i x.1 m + conj (u i) * down i x.1 m)
      ((J f x).1 m)

theorem Coordinates.mode (h : Coordinates d J) (i : ι) {f : 𝓢(ℝ,ℝ)} {z : ℂ}
    (eq : realPacket f = z • d.b i) (x : E) (m : Occ ι) :
    (J f x).1 m = z * up i x.1 m + conj z * down i x.1 m := by
  have step := h f x m
  dsimp only at step
  rw [eq, map_smul, d.b.repr_self, lp.coeFn_smul, lp.coeFn_single] at step
  rw [← step.tsum_eq, tsum_eq_single i]
  · simp
  · intro j hj
    simp [Pi.single_eq_of_ne hj]

theorem Coordinates.positive (h : Coordinates d J) (i : ι) (x : E) :
    ⇑(CurrentModes.smear J (d.g i) x).1 = up i x.1 := by
  funext m
  change (J (re (d.g i)) x).1 m + Complex.I * (J (im (d.g i)) x).1 m = _
  rw [h.mode i (d.first i), h.mode i (d.second i)]
  simp only [map_div₀, map_neg, map_one, map_ofNat, Complex.conj_I]
  linear_combination (norm := ring) (down i x.1 m - up i x.1 m) / 2 * Complex.I_mul_I

theorem Coordinates.negative (h : Coordinates d J) (i : ι) (x : E) :
    ⇑(J (re (d.g i)) x - Complex.I • J (im (d.g i)) x).1 = down i x.1 := by
  funext m
  change (J (re (d.g i)) x).1 m - Complex.I * (J (im (d.g i)) x).1 m = _
  rw [h.mode i (d.first i), h.mode i (d.second i)]
  simp only [map_div₀, map_neg, map_one, map_ofNat, Complex.conj_I]
  linear_combination (norm := ring) (up i x.1 m - down i x.1 m) / 2 * Complex.I_mul_I

/-- Neither a finite-particle restriction nor a number-operator bound
is imposed on x. Invariance under the real field suffices. -/
theorem Coordinates.domain (h : Coordinates d J) (x : E) : x.1 ∈ core ι := by
  intro w
  induction w generalizing x with
  | nil => exact lp.memℓp x.1
  | cons s w ih =>
    cases s with
    | inl i =>
      rw [run, LinearMap.comp_apply, ← h.positive]
      exact ih _
    | inr i =>
      rw [run, LinearMap.comp_apply, ← h.negative]
      exact ih _

theorem Coordinates.creator (h : Coordinates d J) (i : ι) (x : E) :
    embed ι (C i ⟨x.1,h.domain x⟩) = (CurrentModes.smear J (d.g i) x).1 :=
  lp.ext (h.positive i x).symm

/-- The vacuum response is the specified positive-momentum packet,
with no additional normalization or phase. -/
theorem vacuum_series (d : Basis ι) (f : 𝓢(ℝ,ℝ)) (m : Occ ι)
    {z : ℂ} (step : HasSum (fun i ↦ d.b.repr (realPacket f) i * up i (ket 0) m +
      conj (d.b.repr (realPacket f) i) * down i (ket 0) m) z) :
    z = CurrentParticle.one d.b (realPacket f) m := by
  simp only [up_ket, down_ket, Finsupp.zero_apply, Nat.cast_zero, zero_add,
    Real.sqrt_one, Complex.ofReal_one, one_smul, Real.sqrt_zero, Complex.ofReal_zero,
    zero_smul, Pi.zero_apply, mul_zero, add_zero] at step
  rw [← step.tsum_eq]
  by_cases hm : m ∈ range unit
  · obtain ⟨i,rfl⟩ := hm
    rw [CurrentModel.one_coord, tsum_eq_single i]
    · simp [ket]
    · intro k hk
      have ne : unit i ≠ unit k := fun e ↦ hk (Finsupp.single_left_injective
        (one_ne_zero : (1:ℕ) ≠ 0) e.symm)
      simp [ket,ne]
  · have zero := not_ne_iff.mp (mt (CurrentModel.one_support d.b (realPacket f) m) hm)
    rw [zero]
    have off : ∀ i, ket (unit i) m = 0 := by
      intro i
      have ne : m ≠ unit i := fun e ↦ hm ⟨i,e.symm⟩
      simp [ket,ne]
    simp [off]

theorem Coordinates.vacuum (h : Coordinates d J) {Ω : E}
    (vac : Ω.1 = embed ι (state 0)) (f : 𝓢(ℝ,ℝ)) :
    (J f Ω).1 = CurrentParticle.one d.b (realPacket f) := by
  apply lp.ext
  funext m
  have step := h f Ω m
  dsimp only at step
  rw [vac] at step
  exact vacuum_series d f m step

end
end AreaAlgebra.CurrentRealField
