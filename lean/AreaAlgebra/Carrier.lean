import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases

/-!
# A finite standing packet

The inputs from the wave calculation are the angular expansion of the
stationary area, the integrated energy identities and the Fourier bounds
for the bump. The probability measure below is the normalized free energy
at a fixed time. The last step takes the signed scan inequality as input.
-/

open Real MeasureTheory

namespace AreaAlgebra.Carrier

/-- Spatial and temporal displacement terms in a single angular mode.
The coefficients j and p use normalized gradient and curl harmonics. -/
noncomputable def spatial (ℓ σ j : ℝ) : ℝ :=
  (σ + √(ℓ*(ℓ+1))*j)^2 / (ℓ*(ℓ+1)-2)

noncomputable def temporal (ℓ p : ℝ) : ℝ :=
  (√(ℓ*(ℓ+1))*p)^2 / (ℓ*(ℓ-1))

/-- The spatial correction cannot exceed the coordinate penalty. The
time contribution is at most three times the magnetic coefficient squared. -/
theorem angularMode (ℓ σ j p : ℝ) (hl : 2 ≤ ℓ) :
    0 ≤ spatial ℓ σ j ∧ spatial ℓ σ j ≤ σ^2+2*j^2 ∧
    0 ≤ temporal ℓ p ∧ temporal ℓ p ≤ 3*p^2 := by
  have hL : 6 ≤ ℓ*(ℓ+1) := by nlinarith
  have hL' : 0 < ℓ*(ℓ+1)-2 := by linarith
  have ht : 0 < ℓ*(ℓ-1) := by nlinarith
  have hs := Real.sq_sqrt (by linarith : 0 ≤ ℓ*(ℓ+1))
  unfold spatial temporal
  refine ⟨by positivity, (div_le_iff₀ hL').mpr ?_, by positivity, (div_le_iff₀ ht).mpr ?_⟩
  · calc
      _ ≤ (σ^2+2*j^2)*(1+ℓ*(ℓ+1)/2) := by
        have hsq := sq_nonneg (√(ℓ*(ℓ+1))*σ-2*j)
        nlinarith only [hsq, congrArg (fun r : ℝ ↦ r*σ^2) hs,
          congrArg (fun r : ℝ ↦ r*j^2) hs]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [mul_pow, hs]
    have h : ℓ*(ℓ+1) ≤ 3*(ℓ*(ℓ-1)) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg p)]

/-- Passage to all harmonics. The hypotheses on H and P are the two
Parseval bounds, followed by the trace inequality for the paired fields.
All squared norms are divided by the free wave energy. -/
theorem rimTrace {ι : Type*} (ℓ σ j p : ι → ℝ)
    (A T U W H P a : ℝ) (hl : ∀ i, 2 ≤ ℓ i)
    (hA : HasSum (fun i ↦ σ i ^ 2 + 2*j i ^ 2) A)
    (hT : HasSum (fun i ↦ spatial (ℓ i) (σ i) (j i)) T)
    (hU : HasSum (fun i ↦ temporal (ℓ i) (p i)) U)
    (hW : HasSum (fun i ↦ p i ^ 2) W)
    (hH : A ≤ H) (hP : 2*W ≤ P) (htrace : H + P ≤ 2*a + 3*a^2) :
    0 ≤ A-T+U ∧ A-T+U ≤ 3/2*(2*a+3*a^2) := by
  have h i := angularMode (ℓ i) (σ i) (j i) (p i) (hl i)
  have h1 : 0 ≤ T := hasSum_le (fun i ↦ (h i).1) hasSum_zero hT
  have h2 := hasSum_le (fun i ↦ (h i).2.1) hT hA
  have h3 : 0 ≤ U := hasSum_le (fun i ↦ (h i).2.2.1) hasSum_zero hU
  have h4 := hasSum_le (fun i ↦ (h i).2.2.2) hU (hW.mul_left 3)
  constructor <;> linarith only [h1,h2,h3,h4,hH,hP,htrace]

/-- The fourth moment estimate after integrating the virial inequality
twice. U and U₂ are the time-slice metric norms with weights 1 and w².
The last use of finite propagation is isolated in hsupp. -/
theorem radialMoment (t a Y ρ W₂ W₄ U U₂ U₂₀ : ℝ)
    (hr : 0 ≤ ρ) (ht : |t| ≤ 1/4) (h0 : 0 ≤ U₂₀) (hU : U ≤ a^2)
    (h2 : W₂ = Y^2+t^2+2*(U-a^2))
    (h4 : W₄ ≤ ρ^2*Y^2 + 6*t^2*(Y^2-2*a^2) + t^4 + 4*(U₂-U₂₀))
    (hsupp : U₂ ≤ (ρ+|t|)^2*U) :
    W₄-2*t^2*W₂+t^4 ≤ (ρ^2+4*t^2)*Y^2+4*(ρ^2+ρ/2)*a^2 := by
  have h1 : U₂ - t^2*U ≤ (ρ^2+2*ρ*|t|)*U := by
    apply (sub_le_sub hsupp (le_refl (t^2*U))).trans
    rw [← sub_mul, add_sq, sq_abs]
    exact le_of_eq (by ring)
  have hQ : ρ^2+2*ρ*|t| ≤ ρ^2+ρ/2 := by
    linarith only [mul_le_mul_of_nonneg_left ht hr]
  have hB := h1.trans ((mul_le_mul_of_nonneg_left hU (by positivity)).trans
    (mul_le_mul_of_nonneg_right hQ (sq_nonneg a)))
  rw [h2]
  linarith only [h4,hB,h0,mul_nonneg (sq_nonneg t) (sq_nonneg a)]

/-- Upper bound on the second moment of the change in the unclipped lapse. -/
noncomputable def radicand (a b X Y ρ : ℝ) : ℝ :=
  X^2 + b^2/16 + (ρ^2/4+1/16)*Y^2 + (ρ^2+ρ/2)*a^2

section Crossing

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Bound the first absolute moment by the second moment. -/
theorem firstMoment (Z : Ω → ℝ) (hz : Integrable Z μ)
    (h2 : Integrable (fun x ↦ Z x ^ 2) μ) :
    (∫ x, |Z x| ∂μ) ≤ √(∫ x, Z x ^ 2 ∂μ) := by
  let m := ∫ x, |Z x| ∂μ
  have h : 0 ≤ ∫ x, Z x ^ 2 - 2*m*|Z x| + m^2 ∂μ := by
    apply integral_nonneg
    intro x
    change (0 : ℝ) ≤ Z x ^ 2 - 2*m*|Z x| + m^2
    nlinarith only [sq_nonneg (|Z x|-m), sq_abs (Z x)]
  have hi : Integrable (fun x ↦ Z x ^ 2 - 2*m*|Z x|) μ := h2.sub (hz.abs.const_mul _)
  rw [integral_add hi (integrable_const (m^2)),
    integral_sub h2 (hz.abs.const_mul (2*m)), integral_const_mul, integral_const,
    probReal_univ, one_smul] at h
  apply Real.le_sqrt_of_sq_le
  dsimp only [m] at h
  linarith only [h]

/-- Clipping a translated quadratic changes the mean by at most half the
sum of the root second moment and the absolute first signed moment.
This estimate includes an atom at the clipping point. -/
theorem clippedMean (Z : Ω → ℝ) (c : ℝ) (hz : Integrable Z μ)
    (h2 : Integrable (fun x ↦ Z x ^ 2) μ) :
    |(∫ x, max (c + Z x) 0 ∂μ) - max c 0| ≤
      (√(∫ x, Z x ^ 2 ∂μ) + |∫ x, Z x ∂μ|)/2 := by
  have hf : Integrable (fun x ↦ max (c + Z x) 0) μ :=
    ((integrable_const c).add hz).sup (integrable_const 0)
  let D := fun x ↦ 2*(max (c+Z x) 0 - max c 0) - Z x
  have hd : Integrable D μ := ((hf.sub (integrable_const _)).const_mul 2).sub hz
  have hb : ∀ x, |D x| ≤ |Z x| := by
    intro x
    dsimp only [D]
    rw [abs_le, max_def, max_def]
    split_ifs <;> constructor <;> linarith [le_abs_self (Z x), neg_le_abs (Z x)]
  have h : |∫ x, D x ∂μ| ≤ √(∫ x, Z x ^ 2 ∂μ) := by
    have hn := norm_integral_le_integral_norm (μ := μ) D
    simp only [Real.norm_eq_abs] at hn
    exact hn.trans ((integral_mono hd.abs hz.abs hb).trans (firstMoment Z hz h2))
  dsimp only [D] at h
  have hi : Integrable (fun x ↦ max (c+Z x) 0 - max c 0) μ := hf.sub (integrable_const _)
  rw [integral_sub (hi.const_mul 2) hz, integral_const_mul,
    integral_sub hf (integrable_const (max c 0)), integral_const, probReal_univ, one_smul] at h
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h.1,h.2,le_abs_self (∫ x, Z x ∂μ), neg_le_abs (∫ x, Z x ∂μ)]

/-- The two random variables are the scan coordinate z and the centered
squared distance R = |y|² - t². Their odd moments come from inversion.
The support condition comes from finite propagation. -/
structure Moments (μ : Measure Ω) (z R : Ω → ℝ) (t a b X Y ρ : ℝ) : Prop where
  time : |t| ≤ 1/4
  radius : 0 ≤ ρ
  support : ∀ᵐ x ∂μ, z x ≤ 1
  intZ : Integrable z μ
  intR : Integrable R μ
  intZ₂ : Integrable (fun x ↦ z x ^ 2) μ
  intR₂ : Integrable (fun x ↦ R x ^ 2) μ
  intZR : Integrable (fun x ↦ z x * R x) μ
  oddZ : (∫ x, z x ∂μ) = 0
  oddZR : (∫ x, z x * R x ∂μ) = 0
  meanR : |∫ x, R x ∂μ| ≤ Y^2+2*a^2
  secondZ : (∫ x, z x ^ 2 ∂μ) ≤ X^2+t^2*b^2
  secondR : (∫ x, R x ^ 2 ∂μ) ≤ (ρ^2+4*t^2)*Y^2+4*(ρ^2+2*ρ*|t|)*a^2

variable {z R : Ω → ℝ} {t a b X Y ρ : ℝ}

/-- In the inner half of the scan, the coefficient of z lies in [0,1].
The offset c can have either sign. -/
theorem innerLapse (h : Moments μ z R t a b X Y ρ) (A c : ℝ)
    (ha : 0 ≤ A) (ha' : A ≤ 1) :
    |(∫ x, max (c + (A*z x - 1/2*R x)) 0 ∂μ) - max c 0| ≤
      √(radicand a b X Y ρ)/2 + Y^2/4 + a^2/2 := by
  let Z := fun x ↦ A*z x - 1/2*R x
  have hi : Integrable Z μ := (h.intZ.const_mul A).sub (h.intR.const_mul _)
  have hs : (fun x ↦ Z x ^ 2) =
      fun x ↦ A^2 * z x ^ 2 - A*(z x * R x) + 1/4 * R x ^ 2 := by
    funext x
    dsimp only [Z]
    ring
  have hi' : Integrable (fun x ↦ A^2 * z x ^ 2 - A*(z x * R x)) μ :=
    (h.intZ₂.const_mul _).sub (h.intZR.const_mul _)
  have hi2 : Integrable (fun x ↦ Z x ^ 2) μ := by
    rw [hs]
    exact hi'.add (h.intR₂.const_mul _)
  have hm : |∫ x, Z x ∂μ| ≤ Y^2/2+a^2 := by
    dsimp only [Z]
    rw [integral_sub (h.intZ.const_mul A) (h.intR.const_mul (1/2)), integral_const_mul,
      integral_const_mul, h.oddZ, mul_zero, zero_sub, abs_neg, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    linarith only [h.meanR]
  have hv : (∫ x, Z x ^ 2 ∂μ) ≤ radicand a b X Y ρ := by
    rw [hs, integral_add hi' (h.intR₂.const_mul (1/4)),
      integral_sub (h.intZ₂.const_mul (A^2)) (h.intZR.const_mul A),
      integral_const_mul, integral_const_mul, integral_const_mul, h.oddZR, mul_zero, sub_zero]
    have ht : t^2 ≤ 1/16 := by
      have hh := pow_le_pow_left₀ (abs_nonneg t) h.time 2
      rw [sq_abs] at hh
      norm_num at hh
      exact hh
    have hz : A^2 * (∫ x, z x ^ 2 ∂μ) ≤ X^2 + b^2/16 := by
      have hk : A^2 ≤ 1 := by nlinarith only [ha,ha']
      apply (mul_le_mul_of_nonneg_left h.secondZ (sq_nonneg A)).trans
      linarith only [mul_le_mul_of_nonneg_right hk
        (by positivity : 0 ≤ X^2+t^2*b^2), mul_le_mul_of_nonneg_right ht (sq_nonneg b)]
    unfold radicand
    linarith only [hz,h.secondR,mul_le_mul_of_nonneg_right ht (sq_nonneg Y),
      mul_le_mul_of_nonneg_right h.time (mul_nonneg h.radius (sq_nonneg a))]
  apply (clippedMean Z c hi hi2).trans
  linarith only [Real.sqrt_le_sqrt hv, hm]

/-- Normalized free energy of the clipped lapse over the full scan. For
positive offsets the lapse decreases on the support of the wave. -/
theorem lapseError (h : Moments μ z R t a b X Y ρ) (s : ℝ) (hs : |s| ≤ 1/4) :
    |(∫ x, max (-s-(s^2+t^2)/2 + ((1+s)*z x - 1/2*R x)) 0 ∂μ) -
        max (-s-(s^2+t^2)/2) 0| ≤
      √(radicand a b X Y ρ)/2 + Y^2/4 + a^2/2 := by
  rcases le_total s 0 with hneg|hpos
  · exact innerLapse h _ _ (by linarith only [(abs_le.mp hs).1]) (by linarith)
  let F := fun (A c : ℝ) x ↦ max (c + (A*z x - 1/2*R x)) 0
  have hi (A c : ℝ) : Integrable (F A c) μ := by
    have hin : Integrable (fun x ↦ A*z x - 1/2*R x) μ :=
      (h.intZ.const_mul A).sub (h.intR.const_mul _)
    exact ((integrable_const c).add hin).sup (integrable_const 0)
  have hp (A c : ℝ) : 0 ≤ ∫ x, F A c x ∂μ :=
    integral_nonneg (fun _ ↦ le_max_right _ _)
  have hc : -s-(s^2+t^2)/2 ≤ 0 := by nlinarith
  have h0 : -(t^2)/2 ≤ 0 := by nlinarith
  have hin := innerLapse h 1 (-(t^2)/2) zero_le_one le_rfl
  rw [max_eq_right h0, sub_zero, abs_of_nonneg (hp _ _)] at hin
  rw [max_eq_right hc, sub_zero, abs_of_nonneg (hp _ _)]
  apply le_trans _ hin
  apply integral_mono_ae (hi _ _) (hi _ _)
  filter_upwards [h.support] with x hx
  apply max_le_max _ le_rfl
  linarith only [mul_le_mul_of_nonneg_left hx hpos, sq_nonneg s]

end Crossing

/-- Ratio of the squared order-j derivative norm to the squared norm
of (1-|y|²)₊⁶. The recurrence follows from the beta integral in the paper. -/
noncomputable def bumpMoment : ℕ → ℝ
  | 0 => 1
  | j+1 => bumpMoment j * ((12-2*j)*(3+2*j)*(27-2*j)) / (4*(11-2*j))

/-- All six derivative estimates after convolution and dilation. The
lower bound 0.995 on the retained norm is used before squaring. -/
theorem bumpDerivatives (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 6) (v : ℝ)
    (hv : (v*(995/1000))^2 ≤ bumpMoment j*(1001/1000)^(2*j)) :
    v ≤ 8^j := by
  have hl : bumpMoment j*(1001/1000)^(2*j) ≤ ((8:ℝ)^j*(995/1000))^2 := by
    interval_cases j <;> norm_num [bumpMoment]
  have h := le_of_sq_le_sq (hv.trans hl) (by positivity)
  linarith only [h]

/-- Smoothing loss, the directional derivative estimate and the two
first moment estimates after using radial symmetry. -/
theorem bumpRounding :
    bumpMoment 1 / 1000^2 < (5/1000)^2 ∧
    bumpMoment 1 * (1001/1000)^2 < 3*(275/100)^2*(995/1000)^2 ∧
    √(3/29) + 1/1000 < (33/100)*(1001/1000)*(995/1000) ∧
    √(3/29) + 1/1000 < √3*(19/100)*(1001/1000)*(995/1000) := by
  have hu : √(3/29) ≤ 322/1000 := Real.sqrt_le_iff.mpr (by norm_num)
  have hl : 173/100 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  refine ⟨by norm_num [bumpMoment],by norm_num [bumpMoment],?_,?_⟩ <;> linarith only [hu,hl]

/-- Pointwise Fourier estimates. Here p is the squared frequency in
carrier units, v the squared longitudinal component and q the squared
norm of the projected unit polarization. -/
theorem projectedPowers (p v q : ℝ) (hv : 0 ≤ v) (hp : v ≤ p)
    (hproj : v ≤ p*q) (hq : 0 ≤ q) (hunit : q ≤ 1) :
    5*v-4 ≤ p^5*q ∧ 5*(p^4*q) ≤ 4*(p^5*q)+1 := by
  have hp0 := hv.trans hp
  constructor
  · calc
      5*v-4 ≤ v^5 := by
        have h : 0 ≤ (v-1)^2*(v^3+2*v^2+3*v+4) := by positivity
        linarith only [h]
      _ = v^4*v := by ring
      _ ≤ p^4*(p*q) := by gcongr
      _ = _ := by ring
  · have h : 0 ≤ (p-1)^2*(4*p^3+3*p^2+2*p+1)*q := by positivity
    linarith only [h,hunit]

/-- Use the probability density proportional to the squared modulus of
the Fourier transform of AC. The mean condition is the longitudinal
integration by parts. The conclusion bounds both the gradient norm and
the ratio of the squared field norm to the squared gradient norm. -/
theorem projectedEnergy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p v q : Ω → ℝ)
    (hproj : ∀ᵐ x ∂μ, 0 ≤ v x ∧ v x ≤ p x ∧ v x ≤ p x*q x ∧ 0 ≤ q x ∧ q x ≤ 1)
    (iv : Integrable v μ) (i4 : Integrable (fun x ↦ p x ^ 4 * q x) μ)
    (i5 : Integrable (fun x ↦ p x ^ 5 * q x) μ)
    (hmean : 1 ≤ ∫ x, v x ∂μ) :
    1 ≤ (∫ x, p x ^ 5 * q x ∂μ) ∧
    (∫ x, p x ^ 4 * q x ∂μ) ≤ ∫ x, p x ^ 5 * q x ∂μ := by
  have h (x : Ω) (hh : 0 ≤ v x ∧ v x ≤ p x ∧ v x ≤ p x*q x ∧ 0 ≤ q x ∧ q x ≤ 1) :=
    projectedPowers _ _ _ hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2
  have h1 : (∫ x, 5*v x - 4 ∂μ) ≤ ∫ x, p x ^ 5 * q x ∂μ := by
    apply integral_mono_ae _ i5
    · filter_upwards [hproj] with x hx using (h x hx).1
    · exact (iv.const_mul 5).sub (integrable_const 4)
  have h2 : (∫ x, 5*(p x ^ 4 * q x) ∂μ) ≤ ∫ x, 4*(p x ^ 5 * q x) + 1 ∂μ := by
    apply integral_mono_ae (i4.const_mul 5)
    · exact (i5.const_mul 4).add (integrable_const 1)
    · filter_upwards [hproj] with x hx using (h x hx).2
  rw [integral_sub (iv.const_mul 5) (integrable_const 4), integral_const_mul,
    integral_const,probReal_univ,one_smul] at h1
  rw [integral_add (i5.const_mul 4) (integrable_const 1), integral_const_mul,
    integral_const_mul,integral_const,probReal_univ,one_smul] at h2
  constructor <;> linarith only [h1,h2,hmean]

/-- In units of the envelope radius, the four bounds obtained by
integration against twice the carrier frequency. The arguments c, n,
z and y are norms of AC, C ∂ₙA, z AS and y AS after rescaling. -/
theorem averages (c n z y : ℝ) (hc : 0 ≤ c)
    (hC : |2*c^2-1| ≤ (275/100)/2000)
    (hN : 2*n^2 ≤ (275/100)^2 + (275/100)*64/2000)
    (hZ : 2*z^2 ≤ (19/100)^2 + (19/100)*(275/100)/2000)
    (hY : 2*y^2 ≤ (33/100)^2 + (33/100)*(375/100)/2000) :
    70/100 < c ∧ n < 196/100 ∧ z < 135/1000 ∧ y < 235/1000 := by
  have hlo := (abs_le.mp hC).1
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith only [hlo, hc]
  · nlinarith only [hN]
  · nlinarith only [hZ]
  · nlinarith only [hY]

/-- With u = 1/√k and ρ = 2u, the frequency shift 8/(kρ) is 4u. -/
noncomputable def shift (j : ℕ) (u : ℝ) : ℝ := (1+4*u)^j - 1

noncomputable def gradientShift (u : ℝ) : ℝ := shift 5 u + 4*u*(1+4*u)^4

/-- Uniform bounds on the retained Fourier terms for all k ≥ 10⁶. -/
theorem remainders (u : ℝ) (hu : 0 ≤ u) (hs : u ≤ 1/1000) :
    shift 6 u ≤ 25/1000 ∧ 8*shift 4 u ≤ 129/1000 ∧
    gradientShift u ≤ 25/1000 := by
  have h (j : ℕ) : shift j u ≤ shift j (1/1000) := by
    unfold shift
    gcongr
  have hg : gradientShift u ≤ gradientShift (1/1000) := by
    unfold gradientShift
    apply add_le_add (h 5)
    gcongr
  refine ⟨(h 6).trans ?_,(mul_le_mul_of_nonneg_left (h 4) (by norm_num : (0:ℝ) ≤ 8)).trans ?_,
    hg.trans ?_⟩ <;> norm_num [gradientShift,shift]

/-- The four nonnegative wave norms in the moment and trace estimates. -/
structure WaveBounds (u a b X Y : ℝ) : Prop where
  pos : 0 < u
  small : u ≤ 1/1000
  metric : 0 ≤ a ∧ a ≤ u^2
  transverse : 0 ≤ b ∧ b ≤ 3/2*u
  axial : 0 ≤ X ∧ X ≤ 46/100*u
  radial : 0 ≤ Y ∧ Y ≤ 76/100*u

/-- Q is the gradient norm divided by k⁵ and c is the norm of AC.
Take as inputs the triangle estimates for the shifted symbols and the
interpolation bound on a. The conclusion includes the effective frequency. -/
theorem envelope (u a b X Y k e Q c : ℝ)
    (hu : 0 < u) (hs : u ≤ 1/1000) (hk : 0 < k)
    (hc : 70/100 ≤ c) (hQ : c ≤ Q)
    (ha : 0 ≤ a ∧ a ≤ u^2) (hb : 0 ≤ b) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hB : b*Q ≤ u/2*(196/100+8*shift 4 u))
    (hX : X*Q ≤ 2*u*(135/1000+gradientShift u))
    (hY : Y*Q ≤ 2*u*(235/1000+gradientShift u))
    (hE : e*Q ≤ k*(c+shift 6 u)) :
    WaveBounds u a b X Y ∧ e < 104/100*k := by
  obtain ⟨h6,h4,h5⟩ := remainders u hu.le hs
  have hq := hc.trans hQ
  refine ⟨⟨hu,hs,ha,⟨hb,?_⟩,⟨hx,?_⟩,⟨hy,?_⟩⟩,?_⟩
  · linarith only [hB,hu,mul_le_mul_of_nonneg_left hq hb,mul_le_mul_of_nonneg_left h4 hu.le]
  · linarith only [hX,hu,mul_le_mul_of_nonneg_left hq hx,mul_le_mul_of_nonneg_left h5 hu.le]
  · linarith only [hY,hu,mul_le_mul_of_nonneg_left hq hy,mul_le_mul_of_nonneg_left h5 hu.le]
  · have hq' : 0 < Q := by linarith only [hq]
    apply lt_of_mul_lt_mul_right _ hq'.le
    linarith only [hE,hk,mul_le_mul_of_nonneg_left h6 hk.le,
      mul_le_mul_of_nonneg_left hq hk.le,mul_le_mul_of_nonneg_left hQ hk.le]

/-- A uniform numerical bound on the root mean square perturbation
of the unclipped lapse. -/
theorem radicandBound {u a b X Y : ℝ} (h : WaveBounds u a b X Y) :
    √(radicand a b X Y (2*u)) ≤ 624/1000*u := by
  have hu := h.pos
  have hs := h.small
  have ha := h.metric.1
  have hb := h.transverse.1
  have hx := h.axial.1
  have hy := h.radial.1
  have hr : 2*u ≤ 2/1000 := by linarith
  have hA : a ≤ u/1000 := h.metric.2.trans (by nlinarith)
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  unfold radicand
  calc
    _ ≤ (46/100*u)^2 + (3/2*u)^2/16 +
        ((2/1000)^2/4+1/16)*(76/100*u)^2 +
        ((2/1000)^2+(2/1000)/2)*(u/1000)^2 := by
      have hB := h.transverse.2
      have hX := h.axial.2
      have hY := h.radial.2
      gcongr
    _ ≤ _ := by linarith only [sq_nonneg u]

/-- Normalize by the parent entropy. N is the weighted energy divided
by M, d is the actual area coefficient divided by M and S = s_P/M.
The numerical slack is uniform before taking the supremum. -/
theorem profile {u a b X Y : ℝ} (h : WaveBounds u a b X Y)
    (N d K S : ℝ) (hK : |K| ≤ 1/2)
    (hN : |N-K| ≤ √(radicand a b X Y (2*u))/2 + Y^2/4 + a^2/2)
    (hrim : 0 ≤ N-d ∧ N-d ≤ 3/2*(2*a+3*a^2))
    (hS : 10-(2*u)^2/40 ≤ S) (hS' : S ≤ 10) :
    |d/S-K/10| ≤ 319/10000*u := by
  have hu := h.pos
  have hs := h.small
  have hu2 : u^2 ≤ u/1000 := by nlinarith
  have ha : a ≤ u/1000 := h.metric.2.trans hu2
  have ha2 := pow_le_pow_left₀ h.metric.1 ha 2
  have hy2 := pow_le_pow_left₀ h.radial.1 h.radial.2 2
  have hn : |d-K| ≤ 316/1000*u := by
    apply (abs_sub_le d N K).trans
    rw [abs_sub_comm d N, abs_of_nonneg hrim.1]
    linarith only [hrim.2,hN,radicandBound h,hu,hu2,hy2,ha,ha2]
  have hsmin : 999/100 ≤ S := by linarith only [hS,hu2,hs]
  have hsp : 0 < S := by linarith only [hsmin]
  rw [show d/S-K/10 = ((d-K)+(10-S)*K/10)/S by field_simp; ring,
      abs_div, abs_of_pos hsp, div_le_iff₀ hsp]
  apply (abs_add_le _ _).trans
  rw [abs_div, abs_mul, abs_of_nonneg (sub_nonneg.mpr hS'), abs_of_pos (by norm_num : (0:ℝ)<10)]
  linarith only [hn, mul_le_mul_of_nonneg_left hK (sub_nonneg.mpr hS'),hS,hu2,
    mul_le_mul_of_nonneg_left hsmin hu.le,hu]

/-- The mean clipped lapse, with R the centered squared distance. -/
noncomputable def meanLapse {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (z R : Ω → ℝ) (s t : ℝ) : ℝ :=
  ∫ x, max (-s-(s^2+t^2)/2 + ((1+s)*z x - 1/2*R x)) 0 ∂μ

/-- The supremum over an arbitrary family of translated balls. No
discretization or common integration measure is required. -/
theorem uniformProfile {ι Ω : Type*} [Nonempty ι] [MeasurableSpace Ω]
    (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] (z R : ι → Ω → ℝ)
    (s t d : ι → ℝ) (S u a b X Y : ℝ) (h : WaveBounds u a b X Y)
    (hs : ∀ i, |s i| ≤ 1/4)
    (hm : ∀ i, Moments (μ i) (z i) (R i) (t i) a b X Y (2*u))
    (hrim : ∀ i, let N := meanLapse (μ i) (z i) (R i) (s i) (t i)
       0 ≤ N-d i ∧ N-d i ≤ 3/2*(2*a+3*a^2))
    (hS : 10-(2*u)^2/40 ≤ S) (hS' : S ≤ 10) :
    (⨆ i, |d i/S - max (-(s i)-(s i^2+t i^2)/2) 0 / 10|) < 32/1000*u := by
  have hh : 319/10000*u < 32/1000*u := by linarith only [h.pos]
  refine lt_of_le_of_lt (ciSup_le fun i ↦ ?_) hh
  have hk : |max (-(s i)-(s i^2+t i^2)/2) 0| ≤ 1/2 := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith only [(abs_le.mp (hs i)).1,sq_nonneg (s i),sq_nonneg (t i)])
      (by norm_num)
  exact profile h _ _ _ _ hk (lapseError (hm i) (s i) (hs i)) (hrim i) hS hS'

/-- Two-sided displacement bound from the local frequency lower bound
and the norm of the incident label. S is the centered parent ratio. -/
theorem displacement (k e w S q : ℝ) (hk : 0 < k)
    (he : k ≤ e) (hcap : e ≤ 104/100*k) (hw : k ≤ w) (hS : 999/100 ≤ S)
    (hlo : 1/(20*π*e) ≤ q) (hhi : q ≤ 1/(2*π*w*S)) :
    15/1000 < k*q ∧ k*q < 16/1000 := by
  have hP : 314/100 ≤ π := by linarith only [Real.pi_gt_d4]
  have hP' : π ≤ 3142/1000 := by linarith only [Real.pi_lt_d4]
  have he' := hk.trans_le he
  have hw' := hk.trans_le hw
  have hS' : 0 < S := by linarith only [hS]
  constructor
  · apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hlo hk.le)
    rw [← mul_div_assoc, mul_one, lt_div_iff₀ (by positivity)]
    calc
      _ ≤ 15/1000*(20*(3142/1000)*(104/100*k)) := by gcongr
      _ < _ := by linarith only [hk]
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hhi hk.le)
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity)]
    calc
      _ < 16/1000*(2*(314/100)*k*(999/100)) := by linarith only [hk]
      _ ≤ _ := by gcongr

/-- The sharper hyperbolic cosine estimate needed when the tabulated
signal is used at its actual error instead of rounding up to 10⁻⁴. -/
theorem cosh25 : 36*10^9 < cosh 25 := by
  have hl : (271828/100000 : ℝ)^25 ≤ exp 25 := by
    rw [show exp 25 = (exp 1)^25 by
      simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 25]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _
  rw [Real.cosh_eq]
  linarith only [hl, exp_pos (-(25 : ℝ))]

/-- At k = 10⁶, the uniform profile and displacement estimates leave
room for the stated calibration and centered range. -/
theorem budget (η δ B V q : ℝ)
    (hη : η ≤ 1/10^5) (hδ : δ ≤ 32/10^6) (hq : q ≤ 16/10^9)
    (hb : 0 ≤ B) (hB : B ≤ 1400) (hV : V ≤ B^2) :
    η+δ+(B+√(2*V))*q < 961/10^7 := by
  have hr : √(2*V) ≤ 1415/1000*B := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith only [hV, sq_nonneg B]⟩
  have hp := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ B+√(2*V))
  linarith only [hp,hr,hB,hη,hδ]

/-- The example in the paper. J is the finite normalized fourth-order
coefficient. The input hscan is the continuous b = 25 inequality with
the signal floor from Table I. -/
theorem lossAtMillion (η δ B V q J : ℝ)
    (hη : η ≤ 1/10^5) (hδ : δ ≤ 32/10^6) (hq : q ≤ 16/10^9)
    (hb : 0 ≤ B) (hB : B ≤ 1400) (hv : 0 ≤ V) (hV : V ≤ B^2) (hj : 0 ≤ J)
    (hscan : 1043/10^7 ≤ η+δ+(B+√(2*V))*q + 21/(20*cosh 25)*√(V*J)) :
    η+δ+(B+√(2*V))*q < 1/10000 ∧ 784*10^8 < V*J ∧ 40000 < J := by
  have hx := budget η δ B V q hη hδ hq hb hB hV
  have hc : 21/(20*cosh 25) ≤ 21/(20*(36*10^9)) := by
    have h := cosh25
    gcongr
  have hm : 280000 < √(V*J) := by
    linarith only [hx,hscan,mul_le_mul_of_nonneg_right hc (sqrt_nonneg (V*J))]
  have hp : 784*10^8 < V*J := by
    have hs := pow_lt_pow_left₀ hm (by norm_num) (by decide : (2:ℕ) ≠ 0)
    rw [Real.sq_sqrt (mul_nonneg hv hj)] at hs
    linarith only [hs]
  have hmax := hV.trans (pow_le_pow_left₀ hb hB 2)
  exact ⟨by linarith only [hx],hp,
    by linarith only [hp,mul_le_mul_of_nonneg_right hmax hj]⟩

/-- The finite-carrier proposition. The wave inputs are the normalized
Fourier estimates, energy moments, stationary rim bound and centered
parent estimate. The two inequalities for q come from the representative
argument. The final implication uses the continuous scan at k = 10⁶. -/
theorem finiteCarrier {ι Ω : Type*} [Nonempty ι] [MeasurableSpace Ω]
    (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] (z R : ι → Ω → ℝ)
    (s t d : ι → ℝ) (k u a b X Y Q c w e S q δ : ℝ)
    (hk : 10^6 ≤ k) (hu : u = 1/√k)
    (hc : 70/100 ≤ c) (hQ : c ≤ Q)
    (ha : 0 ≤ a ∧ a ≤ u^2) (hb : 0 ≤ b) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hB : b*Q ≤ u/2*(196/100+8*shift 4 u))
    (hX : X*Q ≤ 2*u*(135/1000+gradientShift u))
    (hY : Y*Q ≤ 2*u*(235/1000+gradientShift u))
    (hE : e*Q ≤ k*(c+shift 6 u))
    (hw : k ≤ w) (he : w ≤ e)
    (hlo : 1/(20*π*e) ≤ q) (hhi : q ≤ 1/(2*π*w*S))
    (hS : 10-(2*u)^2/40 ≤ S) (hS' : S ≤ 10)
    (hs : ∀ i, |s i| ≤ 1/4)
    (hm : ∀ i, Moments (μ i) (z i) (R i) (t i) a b X Y (2*u))
    (hrim : ∀ i, let N := meanLapse (μ i) (z i) (R i) (s i) (t i)
       0 ≤ N-d i ∧ N-d i ≤ 3/2*(2*a+3*a^2))
    (hδ : δ = ⨆ i, |d i/S - max (-(s i)-(s i^2+t i^2)/2) 0 / 10|) :
    δ < (32/1000)/√k ∧ k ≤ e ∧ e < 104/100*k ∧
      15/1000 < k*q ∧ k*q < 16/1000 ∧
      (k = 10^6 → ∀ η B V J : ℝ,
        η ≤ 1/10^5 → 0 ≤ B → B ≤ 1400 → 0 ≤ V → V ≤ B^2 → 0 ≤ J →
        1043/10^7 ≤ η+δ+(B+√(2*V))*q + 21/(20*cosh 25)*√(V*J) →
        η+δ+(B+√(2*V))*q < 1/10000 ∧ 784*10^8 < V*J ∧ 40000 < J) := by
  have hk' : 0 < k := by linarith only [hk]
  have hu' : 0 < u := by rw [hu]; positivity
  have hsqrt : 1000 ≤ √k := Real.le_sqrt_of_sq_le (by linarith only [hk])
  have hsmall : u ≤ 1/1000 := by rw [hu]; gcongr
  obtain ⟨h,hcap⟩ := envelope u a b X Y k e Q c hu' hsmall hk' hc hQ ha hb hx hy hB hX hY hE
  have hd : δ < 32/1000*u := by
    rw [hδ]
    exact uniformProfile μ z R s t d S u a b X Y h hs hm hrim hS hS'
  have hmin : 999/100 ≤ S := by
    linarith only [hS,pow_le_pow_left₀ hu'.le hsmall 2]
  obtain ⟨h1,h2⟩ := displacement k e w S q hk' (hw.trans he) hcap.le hw hmin hlo hhi
  refine ⟨hd.trans_eq (by rw [hu]; ring),hw.trans he,hcap,h1,h2,?_⟩
  intro hf η B V J hη h0 hmax hv hV hj hscan
  rw [hf] at h2
  exact lossAtMillion η δ B V q J hη (by linarith only [hd,hsmall])
    (by linarith only [h2]) h0 hmax hv hV hj hscan

/-! ## Exact surface and moment identities before taking bounds -/

/-- The coordinate contribution to 8(A-2V_geom) after the two
divergences are integrated. H is the interior integral of |h|².
The tangential block, mixed row and radial entry are disjoint. -/
theorem coordinatePenalty (H σ mixed tangent : ℝ) :
    let trace := σ^2+2*mixed+tangent
    let contraction := σ^2+mixed
    2*(-3*H+trace) - 2*(-H+contraction) + 4*H + σ^2 - 2*tangent =
     σ^2 + 2*mixed := by
  dsimp
  ring

theorem curvatureShift (σ radial divergence : ℝ)
    (ht : radial + 3*σ + divergence = 0) :
    -radial/2 - σ - divergence = (σ - divergence)/2 := by
  linarith

/-- At the stationary point, the signs of both boundary contributions
are fixed by the signed Hessian. -/
theorem stationaryTerm (f Hess u : ℝ) (hne : Hess ≠ 0) (h : Hess*u + f/2 = 0) :
    8 * (Hess*u^2/2 + f*u/2) = -f^2/Hess := by
  have he : f = -2 * Hess * u := by linarith only [h]
  rw [he]
  field_simp
  ring

/-- A,B,C stand for the integrated weighted kinetic energy, gradient
energy and squared radial derivative. Keeping B-C recovers the exact
fourth-moment acceleration. -/
theorem fourthIdentity (A B C U W₂ U₂dd W₄dd : ℝ)
    (hw : W₂ = A+B) (hu : U₂dd = 2*(A-B)+6*U)
    (ha : W₄dd = 20*(A-B)+8*B+16*C) :
    W₄dd = 12*W₂+4*U₂dd-24*U-16*(B-C) := by
  linarith

theorem fourthAcceleration (Y t a U T W₂ U₂dd W₄dd : ℝ)
    (hw : W₂ = Y^2+t^2+2*(U-a^2)) (ht : 0 ≤ T)
    (ha : W₄dd = 12*W₂+4*U₂dd-24*U-16*T) :
    W₄dd-4*U₂dd ≤ 12*(Y^2-2*a^2)+12*t^2 := by
  linarith only [hw,ht,ha]

end AreaAlgebra.Carrier
