import AreaAlgebra.CurrentDense

/-!
# The actual first two vacuum excitations

The smeared field is applied twice on the energy domain. The first
image has finite energy by a Fourier derivative estimate. The second
has a scalar component and a symmetric pair. No physical net or
dynamical representation is supplied as a parameter.
-/

open Filter MeasureTheory Real Set Topology
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
namespace AreaAlgebra.CurrentExample
open CurrentFock CurrentMomentum CurrentRemoval CurrentQuadrature CurrentOperator
open CurrentDense CurrentParticle CurrentModel CurrentTests
noncomputable section

variable {ι : Type*} (d : Basis ι)

def vacuum : domain d.b := ⟨embed ι (state 0),⟨occupation d 0⟩⟩

theorem first (f : 𝓢(ℝ,ℝ)) : J d.b f (vacuum d) = one d.b (realPacket f) := by
  apply lp.ext
  funext m
  exact CurrentRealField.vacuum_series d f m (series d.b f (vacuum d).1 m)

theorem weight_mem (f : 𝓢(ℝ,ℝ)) : MemLp (weight (realPacket f)) 2 := by
  have a : AEStronglyMeasurable (weight (realPacket f)) volume :=
    (Complex.continuous_ofReal.comp Real.continuous_sqrt).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable _)
  apply (memLp_two_iff_integrable_sq_norm a).mpr
  refine (CurrentModes.wave_integrable (SchwartzMap.derivCLM ℝ ℝ f)).mono'
    (a.norm.pow 2) ?_
  filter_upwards [formula f] with p hp
  rw [Real.norm_of_nonneg (sq_nonneg _), weight, hp, CurrentModes.wave_derivative]
  simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [← mul_assoc, abs_mul_abs_self, ← pow_two, Real.sq_sqrt']
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (norm_nonneg _)) 2

theorem nonzero_degree {m : Occ ι} (h : m ≠ 0) : 0 < Finsupp.degree m := by
  by_contra! hz
  apply h
  exact Finsupp.ext (fun i ↦ Nat.eq_zero_of_le_zero ((Finsupp.le_degree i m).trans hz))

theorem row_one (v : Particle) (m : Occ ι) :
    row d.b (one d.b v) m = if m = 0 then v else 0 := by
  apply d.b.repr.injective
  apply lp.ext
  funext i
  rw [row_coord, down_apply]
  by_cases hm : m = 0
  · simp [hm,one_coord]
  · have off : one d.b v (m+unit i) = 0 := by
      by_contra hn
      obtain ⟨j,hj⟩ := one_support d.b _ _ hn
      have deg := congrArg Finsupp.degree hj
      simp only [unit, map_add, Finsupp.degree_single] at deg
      have := nonzero_degree hm
      omega
    rw [off, mul_zero, ite_eq_right hm, map_zero, lp.coeFn_zero, Pi.zero_apply]

def packet (f : 𝓢(ℝ,ℝ)) : Energy d.b (one d.b (realPacket f)) where
  w m := if m = 0 then (weight_mem f).toLp _ else 0
  weight m := by
    rw [row_one]
    by_cases hm : m = 0
    · simp only [ite_eq_left hm]
      exact (weight_mem f).coeFn_toLp
    · simp only [ite_eq_right hm, map_zero]
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with p hp
      rw [hp, Pi.zero_apply, mul_zero]
  finite := by
    apply summable_of_ne_finset_zero (s := {0})
    intro m hm
    simp only [Finset.mem_singleton] at hm
    simp [hm]

def firstVector (f : 𝓢(ℝ,ℝ)) : domain d.b :=
  ⟨J d.b f (vacuum d),by rw [first]; exact ⟨packet d f⟩⟩

def twice (f g : 𝓢(ℝ,ℝ)) := J d.b f (firstVector d g)

def pair (f g : 𝓢(ℝ,ℝ)) (m : Occ ι) :=
  ∑ i ∈ m.support, d.b.repr (realPacket f) i * up i (one d.b (realPacket g)) m

theorem pair_sum (f g : 𝓢(ℝ,ℝ)) (m : Occ ι) :
    HasSum (fun i ↦ d.b.repr (realPacket f) i * up i (one d.b (realPacket g)) m)
      (pair d f g m) := by
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  rw [up_zero i _ (not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hi)), mul_zero]

theorem decomposition (f g : 𝓢(ℝ,ℝ)) (m : Occ ι) :
    twice d f g m = pair d f g m + inner ℂ (realPacket f) (realPacket g) * ket 0 m := by
  have a := series d.b f (firstVector d g).1 m
  rw [show (firstVector d g).1 = one d.b (realPacket g) from first d g] at a
  change output d.b f (firstVector d g).1 m = _
  rw [show (firstVector d g).1 = one d.b (realPacket g) from first d g]
  have z := removed (b := d.b) (x := one d.b (realPacket g)) f m
  rw [row_one] at z
  have eq := a.unique ((pair_sum d f g m).add z)
  by_cases h : m = 0 <;> simpa [ket,h] using eq

theorem create_one (v : Particle) (m : Occ ι) (i : ι) :
    up i (one d.b v) m =
      ∑ j ∈ m.support, d.b.repr v j * ((√((unit j i : ℝ) + 1) : ℂ) * ket (unit j + unit i) m) := by
  by_cases h : ∃ j, m = unit j + unit i
  · obtain ⟨j,rfl⟩ := h
    have mem : j ∈ (unit j + unit i).support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply]
      simp [unit]
    rw [up_step, one_coord, Finset.sum_eq_single_of_mem j mem]
    · simp [ket,mul_comm]
    · intro k _ hne
      have ne : unit j + unit i ≠ unit k + unit i := fun e ↦ hne
        (Finsupp.single_left_injective (one_ne_zero : (1:ℕ) ≠ 0) (add_right_cancel e.symm))
      simp [ket,ne]
  · have off : up i (one d.b v) m = 0 := by
      by_cases hi : m i = 0
      · exact up_zero _ _ hi
      have le := (atMode i m).mpr (Nat.pos_of_ne_zero hi)
      have hz : one d.b v (m - unit i) = 0 := by
        by_contra hn
        obtain ⟨j,hj⟩ := one_support d.b _ _ hn
        exact h ⟨j,by rw [hj,tsub_add_cancel_of_le le]⟩
      rw [up_apply,hz,mul_zero]
    rw [off]
    symm
    apply Finset.sum_eq_zero
    intro j _
    simp [ket,not_exists.mp h j]

theorem symmetric (f g : 𝓢(ℝ,ℝ)) (m : Occ ι) : pair d f g m = pair d g f m := by
  simp only [pair, create_one, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have e : unit j i = unit i j := by simp [unit, Finsupp.single_apply,eq_comm]
  rw [e, add_comm (unit i), mul_left_comm]

/-- The actual two ordered field products on the vacuum give the
central term in the normalization of (221). -/
theorem commutator (f g : Line) :
    twice d (CurrentModes.embed f) (CurrentModes.embed g) -
      twice d (CurrentModes.embed g) (CurrentModes.embed f) =
    (2 * π * Complex.I * (∫ x, f x * CurrentTests.d g x : ℝ)) • (vacuum d).1 := by
  apply lp.ext
  funext m
  rw [lp.coeFn_sub, Pi.sub_apply, decomposition, decomposition, symmetric,
    add_sub_add_left_eq_sub, ← sub_mul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  change (inner ℂ (CurrentPacket.current f) (CurrentPacket.current g) -
    inner ℂ (CurrentPacket.current g) (CurrentPacket.current f)) * ket 0 m = _
  rw [CurrentPacket.centralTerm]
  rfl

/-- The exhibited action is nonzero for every derivative of a nonzero
real compact test. -/
theorem signal (f : Line) (hf : f ≠ 0) :
    J d.b (CurrentModes.embed (CurrentTests.d f)) (vacuum d) ≠ 0 := by
  rw [first]
  exact fun eq ↦ CurrentPacket.signal f hf ((one d.b).injective
    (eq.trans (map_zero (one d.b)).symm))

/-- An unconditional existence statement. Both the dense field domain
and the two-fold vacuum calculation are realized in the same model. -/
theorem realized : ∃ (I : Set ℕ) (b : Basis I),
    Dense (↑(domain b.b) : Set (Space I)) ∧
    (∀ f, J b.b f (vacuum b) = one b.b (realPacket f)) ∧
    (∀ f, J b.b f (vacuum b) ∈ domain b.b) ∧
    (∀ f : Line, f ≠ 0 → J b.b (CurrentModes.embed (CurrentTests.d f)) (vacuum b) ≠ 0) ∧
    ∀ f g : Line, twice b (CurrentModes.embed f) (CurrentModes.embed g) -
      twice b (CurrentModes.embed g) (CurrentModes.embed f) =
        (2 * π * Complex.I * (∫ x, f x * CurrentTests.d g x : ℝ)) • (vacuum b).1 := by
  obtain ⟨I,⟨b⟩⟩ := available
  exact ⟨I,b,dense b,first b,fun f ↦ (firstVector b f).property,signal b,commutator b⟩

end
end AreaAlgebra.CurrentExample
