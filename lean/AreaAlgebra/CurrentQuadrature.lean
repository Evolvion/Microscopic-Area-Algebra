import AreaAlgebra.CurrentBasis

/-!
# Real smearings giving the two quadratures of a mode

The positive-frequency support determines two real packets with
coefficients 1/2 and -i/2. This removes any independent choice of
annihilation mode or sign in the occupation-space calculation.
-/

open Filter MeasureTheory Real Set
open scoped FourierTransform ComplexConjugate SchwartzMap
namespace AreaAlgebra.CurrentQuadrature
open CurrentMomentum CurrentModes CurrentPacket
noncomputable section

def realPacket (f : 𝓢(ℝ,ℝ)) : Particle :=
  ⟨(finite f).toLp _,by
    filter_upwards [(finite f).coeFn_toLp] with p h hp
    rw [h, smearing, Real.sqrt_eq_zero_of_nonpos hp, Complex.ofReal_zero, zero_mul]⟩

theorem formula (f : 𝓢(ℝ,ℝ)) :
    ∀ᵐ p : ℝ, includeWave (realPacket f) p = (√p : ℂ) * wave f p :=
  (finite f).coeFn_toLp

def re (g : 𝓢(ℝ,ℂ)) := g.postcompCLM Complex.reCLM
def im (g : 𝓢(ℝ,ℂ)) := g.postcompCLM Complex.imCLM
def profile (g : 𝓢(ℝ,ℂ)) (p : ℝ) := 𝓕 g (p / (-2*π))

theorem split (g : 𝓢(ℝ,ℂ)) (p : ℝ) :
    profile g p = wave (re g) p + Complex.I * wave (im g) p := by
  have e : g = (re g).postcompCLM Complex.ofRealCLM +
      Complex.I • (im g).postcompCLM Complex.ofRealCLM := by
    ext1 x
    change g x = ((g x).re : ℂ) + Complex.I * (g x).im
    rw [mul_comm, Complex.re_add_im]
  unfold profile
  conv_lhs => rw [e, FourierTransform.fourier_add, FourierTransform.fourier_smul]
  rfl

theorem reflection (f : 𝓢(ℝ,ℝ)) (p : ℝ) : wave f (-p) = conj (wave f p) := by
  rw [wave_formula, wave_formula, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, neg_mul, Complex.ofReal_neg, neg_mul, mul_neg]

theorem halves {g : 𝓢(ℝ,ℂ)} (pos : tsupport (profile g) ⊆ Ioi 0)
    {p : ℝ} (hp : 0 < p) :
    wave (re g) p = (1/2 : ℂ) * profile g p ∧
    wave (im g) p = (-Complex.I/2) * profile g p := by
  have hz : profile g (-p) = 0 := image_eq_zero_of_notMem_tsupport
    (fun h ↦ (neg_nonpos.mpr hp.le).not_gt (pos h))
  have eq := congrArg (starRingEnd ℂ) hz
  rw [split, reflection, reflection, map_add, map_mul, Complex.conj_I,
    starRingEnd_self_apply, starRingEnd_self_apply, map_zero] at eq
  rw [split]
  constructor
  · linear_combination eq / 2
  · linear_combination (norm := ring) Complex.I / 2 * eq +
      wave (im g) p * Complex.I_mul_I

structure Basis (ι : Type*) where
  b : HilbertBasis ι ℂ Particle
  g : ι → 𝓢(ℝ,ℂ)
  compact : ∀ i, HasCompactSupport (profile (g i))
  positive : ∀ i, tsupport (profile (g i)) ⊆ Ioi 0
  wave : ∀ i, ∀ᵐ p : ℝ, includeWave (b i) p = (√p : ℂ) * profile (g i) p

theorem available : ∃ I : Set ℕ, Nonempty (Basis I) := by
  obtain ⟨I,b,g,h⟩ := CurrentBasis.exists_basis
  exact ⟨I,⟨b,g,fun i ↦ (h i).1,fun i ↦ (h i).2.1,fun i ↦ (h i).2.2⟩⟩

variable {ι : Type*} (d : Basis ι)

theorem Basis.coefficient (i : ι) (f : 𝓢(ℝ,ℝ)) (z : ℂ)
    (value : ∀ p : ℝ, 0 < p → CurrentModes.wave f p = z * profile (d.g i) p) :
    realPacket f = z • d.b i := by
  apply includeWave.injective
  rw [map_smul]
  apply Lp.ext
  filter_upwards [formula f, d.wave i, Lp.coeFn_smul z (includeWave (d.b i))] with p hf hg hs
  rw [hf, hs, Pi.smul_apply, smul_eq_mul, hg]
  rcases le_or_gt p 0 with hp|hp
  · simp [Real.sqrt_eq_zero_of_nonpos hp]
  · rw [value p hp, mul_left_comm]

theorem Basis.first (i : ι) : realPacket (re (d.g i)) = (1/2 : ℂ) • d.b i :=
  d.coefficient i _ _ fun _ hp ↦ (halves (d.positive i) hp).1

theorem Basis.second (i : ι) : realPacket (im (d.g i)) = (-Complex.I/2) • d.b i :=
  d.coefficient i _ _ fun _ hp ↦ (halves (d.positive i) hp).2

end
end AreaAlgebra.CurrentQuadrature
