import AreaAlgebra.CurrentLemma

/-!
# The scalar in the real current commutator

This also verifies the normalization stated in Appendix H.1. The main
stress comparison needs only scalarity and positive-frequency tests.
Here we use the explicit wave function √p times the Fourier transform
on p > 0 to recover the real-space coefficient, including its sign.
-/

open Filter MeasureTheory Real
open scoped FourierTransform ComplexConjugate
namespace AreaAlgebra.CurrentCoefficient
open CurrentTests CurrentModes CurrentLemma

/-- Reflection of momentum for a real test. -/
theorem reflect (f : Line) (p : ℝ) :
    wave (embed f) (-p) = conj (wave (embed f) p) := by
  rw [wave_formula, wave_formula, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, neg_mul, Complex.ofReal_neg, neg_mul, mul_neg]

/-- Plancherel with the angular-frequency measure dp used in the paper. -/
theorem pairing (f g : Line) :
    (∫ p, inner ℂ (wave (embed f) p) (wave (embed g) p)) =
      (2 * π : ℂ) * (∫ x, f x * g x : ℝ) := by
  let u := (embed f).postcompCLM Complex.ofRealCLM
  let v := (embed g).postcompCLM Complex.ofRealCLM
  have hn : |(-2:ℝ) * π| = 2 * π := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    norm_num
  have h := Measure.integral_comp_div (fun p ↦ inner ℂ (𝓕 u p) (𝓕 v p)) (-2 * π)
  rw [hn, Complex.real_smul, SchwartzMap.integral_inner_fourier_fourier] at h
  refine h.trans ?_
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, ← integral_complex_ofReal]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  change inner ℂ (f x : ℂ) (g x : ℂ) = ↑(f x * g x)
  rw [RCLike.inner_apply', Complex.conj_ofReal, Complex.ofReal_mul]

/-- Use zero extension to negative momenta. The real square root
already implements that extension. -/
noncomputable def packet (f : Line) (p : ℝ) : ℂ :=
  (√p : ℂ) * wave (embed f) p

theorem product (f g : Line) (p : ℝ) :
    inner ℂ (packet f p) (packet g p) =
      (max p 0 : ℝ) * inner ℂ (wave (embed f) p) (wave (embed g) p) := by
  rw [packet, packet, RCLike.inner_apply', map_mul, Complex.conj_ofReal, RCLike.inner_apply']
  rcases le_total 0 p with hp | hp
  · rw [max_eq_left hp]
    have hs : (↑(√p) : ℂ)^2 = ↑p := by exact_mod_cast Real.sq_sqrt hp
    calc
      _ = (↑(√p) : ℂ)^2 * (conj (wave (embed f) p) * wave (embed g) p) := by ring
      _ = _ := by rw [hs]
  · simp [Real.sqrt_eq_zero_of_nonpos hp, max_eq_right hp]

/-- Put the reversed pairing on the negative half-line. The two
positive parts combine to the multiplier p, which equals i times
the Fourier multiplier of differentiation. -/
theorem signed (f g : Line) (p : ℝ) :
    inner ℂ (packet f p) (packet g p) - inner ℂ (packet g (-p)) (packet f (-p)) =
      Complex.I * inner ℂ (wave (embed f) p) (wave (embed (d g)) p) := by
  have hd : embed (d g) = SchwartzMap.derivCLM ℝ ℝ (embed g) := by
    ext x
    exact d_apply g x
  have hp : (max p 0 : ℝ) - max (-p) 0 = p := by
    rcases le_total 0 p with h | h <;> simp [h]
  rw [product, product, reflect, reflect, RCLike.inner_apply', RCLike.inner_apply',
    starRingEnd_self_apply, mul_comm (wave (embed g) p), ← sub_mul, ← Complex.ofReal_sub, hp,
    hd, wave_derivative, RCLike.inner_apply']
  linear_combination (norm := ring) (p : ℂ) * conj (wave (embed f) p) *
    wave (embed g) p * Complex.I_mul_I

/-- Antisymmetrization of the one-particle inner product. -/
theorem central (f g : Line) (u v : CurrentAffine.Wave)
    (hu : ∀ᵐ p : ℝ, u p = packet f p) (hv : ∀ᵐ p : ℝ, v p = packet g p) :
    inner ℂ u v - inner ℂ v u =
      2 * π * Complex.I * (∫ x, f x * d g x : ℝ) := by
  have h : (∫ p : ℝ, inner ℂ (u p) (v p) - inner ℂ (v (-p)) (u (-p))) =
      ∫ p, Complex.I * inner ℂ (wave (embed f) p) (wave (embed (d g)) p) := by
    have neg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
    apply integral_congr_ae
    filter_upwards [hu, hv, neg.ae hu, neg.ae hv] with p a b c e
    rw [a,b,c,e]
    exact signed f g p
  rw [integral_sub (L2.integrable_inner (𝕜 := ℂ) u v)
    (L2.integrable_inner (𝕜 := ℂ) v u).comp_neg,
    integral_neg_eq_self (fun p ↦ inner ℂ (v p) (u p)), integral_const_mul, pairing] at h
  rw [L2.inner_def, L2.inner_def, h]
  ring

variable {A S T H K B R : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  {i : H →ₗᵢ[ℂ] K} {j : K →ₗᵢ[ℂ] B} {L : R →ₗᵢ[ℂ] B}
  {Y : Line →ₗ[ℝ] Module.End ℂ H} {Ω : H}

omit [CompleteSpace R] in
/-- The ambient Weyl derivative at the vacuum determines the compressed
vacuum vector uniquely. The factor i is removed before projecting. -/
theorem identify (e : Domain Y Ω i j S T) (f : Line) (x : R)
    (hd : HasDerivAt (fun t ↦ e.cuts.W f t (j (i Ω))) (Complex.I • L x) (0 : ℝ)) :
    P j (L x) = j (i (Y f Ω)) := by
  obtain ⟨v,hv,proj⟩ := (e.cuts.gen f).derivative Ω
  have he : L x = v := smul_right_injective B Complex.I_ne_zero (hd.unique hv)
  rw [he]
  exact congrArg j proj

/-- On real tests the level multiplying the usual central term is
exactly the one-particle Gram factor. This calculation precedes
saturation and uses no comparison stress flow. -/
theorem commutator (u : Affine j L A) (e : Domain Y Ω i j S T) (x : Line → R)
    (model : ∀ f, ∀ᵐ p : ℝ, u.ψ (x f) p = packet f p)
    (hd : ∀ f, HasDerivAt (fun t ↦ e.cuts.W f t (j (i Ω))) (Complex.I • L (x f)) (0 : ℝ)) :
    ∃ η : ℝ, (∀ v w, inner ℂ (P j (L v)) (P j (L w)) = (η : ℂ) * inner ℂ v w) ∧
      ∀ f g v, Y f (Y g v) - Y g (Y f v) =
        (2 * π * Complex.I * η * (∫ t, f t * d g t : ℝ) : ℂ) • v := by
  obtain ⟨η,gram⟩ := CurrentLevel.uniform u.action u.irreducible
  have normalized (f g : Line) :
      inner ℂ (Y f Ω) (Y g Ω) = (η : ℂ) * inner ℂ (u.ψ (x f)) (u.ψ (x g)) := by
    have h := gram (x f) (x g)
    rw [identify e f _ (hd f), identify e g _ (hd g), j.inner_map_map, i.inner_map_map] at h
    rw [u.ψ.inner_map_map, h]
  refine ⟨η,gram,fun f g v ↦ ?_⟩
  obtain ⟨r,hr⟩ := e.scalar f g
  have unit : inner ℂ Ω Ω = 1 := by
    rw [inner_self_eq_norm_sq_to_K, e.spectrum.unit]
    norm_num
  have eq := congrArg (inner ℂ Ω) (hr Ω)
  rw [inner_sub_right, ← e.cuts.sym f Ω, ← e.cuts.sym g Ω, normalized, normalized, ← mul_sub,
    central f g _ _ (model f) (model g), inner_smul_right, unit, mul_one] at eq
  rw [hr, ← eq]
  congr 1
  ring

end AreaAlgebra.CurrentCoefficient
