import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A second variation invisible to the linear stress charge

The derivatives below are with respect to the pulse amplitude. The three
functions F, K, H are spatial derivatives of the uniformizing map. The
geometric equation for the chord and the CFT stress law are written
inputs. The file verifies the cancellation, the log derivatives of
a chord from its first two iterates, and strict signs in the two tests.
-/

open Filter MeasureTheory Topology Real

namespace AreaAlgebra.SecondVariation

noncomputable def schwarz (F K H : ℝ → ℝ) (t : ℝ) :=
  H t / F t - 3/2 * (K t / F t)^2

noncomputable def quotientSlope (H F : ℝ → ℝ) (t : ℝ) :=
  (deriv H t * F t - H t * deriv F t) / (F t)^2

theorem schwarzSlope {F K H : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ F t)
    (hk : DifferentiableAt ℝ K t) (hh : DifferentiableAt ℝ H t) (h : F t ≠ 0) :
    deriv (schwarz F K H) t =
      quotientSlope H F t - 3*(K t/F t)*quotientSlope K F t := by
  have hd := (hh.hasDerivAt.fun_div hf.hasDerivAt h).sub
    (((hk.hasDerivAt.fun_div hf.hasDerivAt h).fun_pow 2).const_mul (3/2))
  refine hd.deriv.trans ?_
  simp only [quotientSlope, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem slopeDerivative {F H : ℝ → ℝ} (hf : F 0 = 1) (hh : H 0 = 0)
    (f : DifferentiableAt ℝ F 0) (h : DifferentiableAt ℝ H 0)
    (f' : DifferentiableAt ℝ (deriv F) 0) (h' : DifferentiableAt ℝ (deriv H) 0) :
    HasDerivAt (quotientSlope H F)
      (deriv (deriv H) 0 - 2*deriv H 0 * deriv F 0) 0 := by
  have hd := ((h'.hasDerivAt.fun_mul f.hasDerivAt).sub
    (h.hasDerivAt.fun_mul f'.hasDerivAt)).fun_div (f.hasDerivAt.fun_pow 2) (by simp [hf])
  convert hd using 1
  · rfl
  simp [hf,hh]
  ring

/-- Cancellation for the second jet of the two flows. The input
H''(0) = 3(h'')² + 2h'h''' follows by the choice of acceleration. -/
theorem cancel {F K H : ℝ → ℝ} (hf : F 0 = 1) (hk : K 0 = 0) (hh : H 0 = 0)
    (smooth : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ F t ∧
        DifferentiableAt ℝ K t ∧ DifferentiableAt ℝ H t)
    (f' : DifferentiableAt ℝ (deriv F) 0) (k' : DifferentiableAt ℝ (deriv K) 0)
    (h' : DifferentiableAt ℝ (deriv H) 0)
    (acc : deriv (deriv H) 0 = 3 * deriv K 0 ^ 2 + 2 * deriv F 0 * deriv H 0) :
    deriv (schwarz F K H) 0 = deriv H 0 ∧ HasDerivAt (deriv (schwarz F K H)) 0 0 := by
  obtain ⟨f,k,h⟩ := smooth.self_of_nhds
  have hn : F 0 ≠ 0 := by simp [hf]
  constructor
  · rw [schwarzSlope f k h hn]
    simp [quotientSlope,hk,hf,hh]
  have hd := (slopeDerivative hf hh f h f' h').sub
    (((k.hasDerivAt.fun_div f.hasDerivAt hn).const_mul 3).fun_mul
      (slopeDerivative hf hk f k f' k'))
  have he : deriv (schwarz F K H) =ᶠ[𝓝 0] fun t ↦
      quotientSlope H F t - 3*(K t/F t)*quotientSlope K F t := by
    filter_upwards [smooth, f.continuousAt.eventually_ne hn] with t hs ht
    exact schwarzSlope hs.1 hs.2.1 hs.2.2 ht
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert hd using 1
  simp [quotientSlope,acc,hf,hk]
  ring

/-- The diagonal product minus the ordered second iterate of the
integral equation for the chord. -/
theorem green {a l : ℝ} (hal : a < l) (x y : ℝ) :
    (x-a)*(l-x)/(l-a) * ((y-a)*(l-y)/(l-a)) -
      (x-a)*(y-x)*(l-y)/(l-a) = ((x-a)*(l-y)/(l-a))^2 := by
  have hn := sub_pos.mpr hal
  field_simp
  ring

/-- Normalizing the chord by its vacuum value removes the constant
and leaves the integrated Green kernel P as the sole second variation. -/
theorem logChord {Y : ℝ → ℝ} {M P : ℝ} (hy : Y 0 = 1)
    (smooth : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ Y t)
    (h₁ : deriv Y 0 = -M/2) (h₂ : HasDerivAt (deriv Y) ((M^2-P)/4) 0) :
    deriv (fun t ↦ log (Y t)) 0 = -M/2 ∧
    HasDerivAt (deriv (fun t ↦ log (Y t))) (-P/4) 0 := by
  have h := smooth.self_of_nhds
  have hn : Y 0 ≠ 0 := by simp [hy]
  constructor
  · rw [(h.hasDerivAt.log hn).deriv, h₁, hy, div_one]
  have he : deriv (fun t ↦ log (Y t)) =ᶠ[𝓝 0] fun t ↦ deriv Y t / Y t := by
    filter_upwards [smooth, h.continuousAt.eventually_ne hn] with t ht hu
    exact (ht.hasDerivAt.log hu).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert h₂.fun_div h.hasDerivAt hn using 1
  rw [h₁,hy]
  ring

/-- A positive exterior bump has pointwise strictly ordered kernels
at the two translated locations. -/
theorem exterior {y x : ℝ} (h : x < y) :
    0 < 1 / (y+1-x)^4 ∧ 1 / (y+1-x)^4 < 1 / (y-x)^4 := by
  have hh : 0 < y-x := sub_pos.mpr h
  have h₁ : y-x < y+1-x := by linarith
  exact ⟨one_div_pos.mpr (pow_pos (hh.trans h₁) _),
    one_div_lt_one_div_of_lt (by positivity)
      (pow_lt_pow_left₀ h₁ hh.le (by decide : 4 ≠ 0))⟩

/-- Strict comparison under a nonzero averaging measure. -/
theorem strictAverage {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (hu : 0 < μ Set.univ) {a b : Ω → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hlt : ∀ᵐ x ∂μ, a x < b x) : (∫ x, a x ∂μ) < ∫ x, b x ∂μ := by
  have he : Function.support (fun x ↦ b x - a x) =ᵐ[μ] Set.univ := by
    filter_upwards [hlt] with x hx
    simp [Function.mem_support, (sub_pos.mpr hx).ne']
  have hn : (0 : Ω → ℝ) ≤ᵐ[μ] (fun x ↦ b x - a x) := by
    filter_upwards [hlt] with x hx
    exact (sub_pos.mpr hx).le
  have hp := (integral_pos_iff_support_of_nonneg_ae hn (hb.sub ha)).mpr
    (by rw [measure_congr he]; exact hu)
  rwa [integral_sub hb ha, sub_pos] at hp

/-- The kernel comparison holds away from the boundary of the square.
The measure can incorporate any positive radial weight. -/
theorem quadraticOrder {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (hu : 0 < μ Set.univ) {K a b c d : Ω → ℝ}
    (ha : Integrable (fun x ↦ K x ^ 2 * a x * b x) μ)
    (hc : Integrable (fun x ↦ K x ^ 2 * c x * d x) μ)
    (hlt : ∀ᵐ x ∂μ, 0 < K x ∧ 0 < a x ∧ a x < c x ∧ 0 < b x ∧ b x < d x) :
    (∫ x, K x ^ 2 * a x * b x ∂μ) < ∫ x, K x ^ 2 * c x * d x ∂μ := by
  apply strictAverage hu ha hc
  filter_upwards [hlt] with x hx
  obtain ⟨hk, h₁, h₂, h₃, h₄⟩ := hx
  exact mul_lt_mul_of_pos_of_nonneg' (mul_lt_mul_of_pos_left h₂ (by positivity))
    h₄.le h₃ (by have := h₁.trans h₂; positivity)

/-- Strict sign of the second response of the two separated stress
insertions. A and B are the prefactors of the two-point and mean terms. -/
theorem stressOrder {A B P₀ P₁ M₀ M₁ f₀ f₁ g₀ g₁ : ℝ}
    (ha : 0 < A) (hb : 0 < B) (hp : P₁ < P₀) (hm : 0 < M₁) (hm' : M₁ < M₀)
    (hf : 0 < f₁) (hf' : f₁ < f₀) (hg : 0 < g₁) (hg' : g₁ < g₀) :
    A*(P₁+4*M₁^2)+B*f₁*g₁ < A*(P₀+4*M₀^2)+B*f₀*g₀ := by
  have hq := pow_lt_pow_left₀ hm' hm.le (by decide : 2 ≠ 0)
  have := hf.trans hf'
  apply add_lt_add (mul_lt_mul_of_pos_left (by linarith only [hp,hq]) ha)
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hf' hb) hg).trans
    (mul_lt_mul_of_pos_left hg' (by positivity))

/-- Strict positivity for a single pulse. The measure can include
the interval variable and the radial probability density. -/
theorem quadraticPositive {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (hu : 0 < μ Set.univ) {K a b : Ω → ℝ}
    (hi : Integrable (fun x ↦ K x ^ 2 * a x * b x) μ)
    (hp : ∀ᵐ x ∂μ, 0 < K x ∧ 0 < a x ∧ 0 < b x) :
    0 < ∫ x, K x ^ 2 * a x * b x ∂μ := by
  have he : ∫ _ : Ω, (0:ℝ) ∂μ = 0 := by simp
  rw [← he]
  apply strictAverage hu (integrable_zero _ _ _) hi
  filter_upwards [hp] with x hx
  obtain ⟨hk, ha, hb⟩ := hx
  positivity

theorem stressPositive {A B P M f g : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hp : 0 < P) (hf : 0 < f) (hg : 0 < g) :
    0 < B*f*g ∧ B*f*g < A*(P+4*M^2)+B*f*g := by
  exact ⟨by positivity, lt_add_of_pos_left _ (by positivity)⟩

end AreaAlgebra.SecondVariation
