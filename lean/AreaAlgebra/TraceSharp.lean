import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Filter MeasureTheory
open scoped Topology

/-!
# Lower bounds for the two comparison traces in Theorem 20

X is the closed ball. The map J includes continuous tests in the
energy calculation's ordinary L² space. Q is the adjoint of the fit,
and W denotes multiplication by the square root of the lapse. We
work on a fixed shell in rescaled momentum. The Fourier trace
identities and change of variables are inputs to the last theorem.
-/

namespace AreaAlgebra.TraceSharp

/-- A geometric envelope on the Taylor remainder at growing frequency. -/
theorem factorial (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (h : r ≤ n/8) :
    r^n / (n.factorial:ℝ) ≤ (1/2:ℝ)^n := by
  have he : Real.exp 1 ≤ 4 := by
    have hh := Real.exp_bound_div_one_sub_of_interval
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    rw [show (1:ℝ) = 1/2+1/2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1/2)]
  have he' := Real.pow_div_factorial_le_exp (n:ℝ) (by positivity) n
  rw [← mul_one (n:ℝ)] at he'
  rw [Real.exp_nat_mul, mul_one] at he'
  calc
    _ ≤ ((n:ℝ)/8)^n / (n.factorial:ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hr h _) (by positivity)
    _ = ((n:ℝ)^n / (n.factorial:ℝ)) / 8^n := by rw [div_pow, div_right_comm]
    _ ≤ (Real.exp 1)^n / 8^n := div_le_div_of_nonneg_right he' (by positivity)
    _ ≤ (4:ℝ)^n / 8^n :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le he _) (by positivity)
    _ = (1/2:ℝ)^n := by rw [← div_pow]; norm_num

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

noncomputable def wave (u : C(X, ℂ)) : C(X, ℂ) := ⟨fun x ↦ Complex.exp (u x), by fun_prop⟩

noncomputable def taylor (n : ℕ) (u : C(X, ℂ)) : C(X, ℂ) :=
  ⟨fun x ↦ ∑ j ∈ Finset.range (n+1), (u x)^j / (j.factorial:ℂ), by fun_prop⟩

/-- The factor two in the complex series bound is absorbed in the
geometric envelope. The paper can use the sharper imaginary-axis bound. -/
theorem approximation (n : ℕ) (u : C(X, ℂ)) (hu : ‖u‖ ≤ n/8) :
    ‖wave u - taylor n u‖ ≤ (1/2:ℝ)^n := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
  have hx := (u.norm_coe_le_norm x).trans hu
  have ha : ‖u x‖ / ((n+1).succ:ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith
  refine (Complex.exp_bound' ha).trans ?_
  have hb := factorial (n+1) (norm_nonneg (u x)) (by push_cast; linarith)
  linarith only [mul_le_mul_of_nonneg_right hb (show (0:ℝ) ≤ 2 by norm_num),
    pow_succ (1/2:ℝ) n]

/-- Reproduction bounds the error after any contraction W. -/
theorem reproduction (J : C(X, ℂ) →L[ℂ] E) (Q W : E →L[ℂ] E)
    (n : ℕ) (u : C(X, ℂ)) (M : ℝ) (hM : ‖Q‖ ≤ M) (hW : ‖W‖ ≤ 1)
    (hu : ‖u‖ ≤ n/8) (hp : Q (J (taylor n u)) = J (taylor n u)) :
    ‖W (J (wave u))‖ - ‖W (Q (J (wave u)))‖ ≤
      (1+M)*‖J‖*(1/2:ℝ)^n := by
  have hM0 := (norm_nonneg Q).trans hM
  refine (norm_sub_norm_le _ _).trans ?_
  rw [← map_sub]
  refine (W.le_of_opNorm_le hW _).trans ?_
  rw [one_mul]
  let d := J (wave u - taylor n u)
  have he : J (wave u) - Q (J (wave u)) = d - Q d := by
    unfold d
    rw [map_sub, map_sub, hp]
    abel
  have hd : ‖d‖ ≤ ‖J‖*(1/2:ℝ)^n :=
    (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left (approximation n u hu) (norm_nonneg _))
  rw [he, mul_assoc]
  refine (norm_sub_le d (Q d)).trans ?_
  linarith only [Q.le_of_opNorm_le hM d, hd, mul_le_mul_of_nonneg_left hd hM0]

/-- The angular dependence of the fitted plane wave need not be radial.
The constant is uniform over the rescaled shell. -/
theorem shellNorm (J : C(X, ℂ) →L[ℂ] E) (Q : ℕ → E →L[ℂ] E) (M a : ℝ)
    (hM : ∀ n, ‖Q n‖ ≤ M) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ (u : C(X, ℂ)) (W : E →L[ℂ] E), ‖u‖ ≤ n/8 →
      ‖W‖ ≤ 1 → Q n (J (taylor n u)) = J (taylor n u) →
      2*a ≤ ‖W (J (wave u))‖ → a ≤ ‖W (Q n (J (wave u)))‖ := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul ((1+M)*‖J‖)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const ha] with n hn
  intro u W hu hw hp h
  linarith only [hn, h, reproduction J (Q n) W n u M (hM n) hw hu hp]

variable {α : Type*} [MeasurableSpace α]

/-- Shell volume scales as n³. The two Fourier multipliers supply the
remaining powers, respectively −1 and +1. -/
theorem shellMass (μ : Measure α) [IsFiniteMeasure μ] (r f g : α → ℝ)
    (n a : ℝ) (hn : 0 < n) (ha : 0 < a)
    (hr : ∀ y, r y ∈ Set.Icc (n/16) (n/8))
    (hf : ∀ y, a ≤ f y) (hg : ∀ y, a ≤ g y)
    (hi : Integrable (fun y ↦ f y ^ 2 / r y) μ)
    (hj : Integrable (fun y ↦ g y ^ 2 * r y) μ) :
    8 * μ.real Set.univ * a^2 * n^2 ≤ n^3 * ∫ y, f y ^ 2 / r y ∂μ ∧
    μ.real Set.univ * a^2 / 16 * n^4 ≤ n^3 * ∫ y, g y ^ 2 * r y ∂μ := by
  have h₁ := integral_mono (integrable_const (a^2 / (n/8))) hi (by
    intro y
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ ha.le (hf y) 2)
      (lt_of_lt_of_le (by positivity) (hr y).1) (hr y).2)
  have h₂ := integral_mono (integrable_const (a^2 * (n/16))) hj (by
    intro y
    exact mul_le_mul (pow_le_pow_left₀ ha.le (hg y) 2) (hr y).1
      (by positivity) (sq_nonneg _))
  rw [integral_const, smul_eq_mul] at h₁ h₂
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ n^3))
    exact le_of_eq (by field_simp)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ n^3))
    exact le_of_eq (by ring)

/-- Lower orders for both traces. The measure includes the Fourier
normalization on 1/16 ≤ |y| ≤ 1/8, and r n y is |n y|. The last two
hypotheses restrict the positive Fourier integrals to that shell. -/
theorem traceOrders (μ : Measure α) [IsFiniteMeasure μ] (hμ : 0 < μ.real Set.univ)
    (J : C(X, ℂ) →L[ℂ] E) (Q : ℕ → E →L[ℂ] E) (W : E →L[ℂ] E)
    (u : ℕ → α → C(X, ℂ)) (r : ℕ → α → ℝ) (T₁ T₂ : ℕ → ℝ)
    (M a : ℝ) (hM : ∀ n, ‖Q n‖ ≤ M) (hW : ‖W‖ ≤ 1) (ha : 0 < a)
    (hr : ∀ (n : ℕ) y, r n y ∈ Set.Icc ((n:ℝ)/16) ((n:ℝ)/8))
    (hu : ∀ n y, ‖u n y‖ ≤ r n y)
    (hp : ∀ n y, Q n (J (taylor n (u n y))) = J (taylor n (u n y)))
    (hw : ∀ n y, 2*a ≤ ‖J (wave (u n y))‖ ∧ 2*a ≤ ‖W (J (wave (u n y)))‖)
    (h₁ : ∀ n, let F := fun y ↦ ‖Q n (J (wave (u n y)))‖^2 / r n y
               Integrable F μ ∧ (n:ℝ)^3 * (∫ y, F y ∂μ) ≤ T₁ n)
    (h₂ : ∀ n, let G := fun y ↦ ‖W (Q n (J (wave (u n y))))‖^2 * r n y
               Integrable G μ ∧ (n:ℝ)^3 * (∫ y, G y ∂μ) ≤ T₂ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^2 ≤ T₁ n ∧ c*(n:ℝ)^4 ≤ T₂ n := by
  refine ⟨μ.real Set.univ * a^2 / 16, by positivity, ?_⟩
  filter_upwards [shellNorm J Q M a hM ha, eventually_gt_atTop 0] with n hn hn0
  have h := shellMass μ (r n) (fun y ↦ ‖Q n (J (wave (u n y)))‖)
    (fun y ↦ ‖W (Q n (J (wave (u n y))))‖) n a (by exact_mod_cast hn0) ha (hr n)
    (fun y ↦ hn (u n y) (ContinuousLinearMap.id ℂ E) ((hu n y).trans (hr n y).2)
      ContinuousLinearMap.norm_id_le (hp n y) (hw n y).1)
    (fun y ↦ hn (u n y) W ((hu n y).trans (hr n y).2) hW (hp n y) (hw n y).2)
    (h₁ n).1 (h₂ n).1
  refine ⟨le_trans ?_ (h.1.trans (h₁ n).2), h.2.trans (h₂ n).2⟩
  linarith only [show 0 ≤ μ.real Set.univ * a^2 * (n:ℝ)^2 by positivity]

end AreaAlgebra.TraceSharp
