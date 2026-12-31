import AreaAlgebra.CurrentTests
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# The first-order commutator estimate for real line tests

Use the full Fourier line for upper bounds. Mathlib uses frequency ξ
in cycles, so the momentum weight is |2πξ|. The constant κ in the
field graph estimate absorbs the Fourier normalization. Plancherel,
differentiation and Cauchy–Schwarz then bound the commutator in terms
of ordinary L² norms of tests and their first derivatives.
-/

open Real MeasureTheory
open scoped FourierTransform SchwartzMap ContDiff LineDeriv
namespace AreaAlgebra.CurrentEnergy
open CurrentTests

noncomputable section

def test (f : Line) : 𝓢(ℝ, ℂ) :=
  (f.hasCompactSupport.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp f.contDiff)

/-- Norm of a test with momentum weight to the power n in the squared norm. -/
def moment (n : ℕ) (f : Line) : ℝ :=
  √(∫ ξ : ℝ, |2*π*ξ|^n * ‖𝓕 (test f) ξ‖^2)

theorem moment_nonneg (n : ℕ) (f : Line) : 0 ≤ moment n f := Real.sqrt_nonneg _

theorem plancherel (f : Line) : (∫ ξ : ℝ, ‖𝓕 (test f) ξ‖^2) = q f ^ 2 := by
  rw [SchwartzMap.integral_norm_sq_fourier, q_sq]
  apply integral_congr_ae
  filter_upwards with x
  change ‖(f x : ℂ)‖^2 = (f x)^2
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem mass (f : Line) : moment 0 f = q f := by
  simp only [moment, pow_zero, one_mul, plancherel, Real.sqrt_sq (q_nonneg f)]

theorem differentiate (f : Line) : test (d f) = ∂_{(1:ℝ)} (test f) := by
  ext x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  exact ((hasDeriv f x).ofReal_comp.deriv).symm

theorem momentum (f : Line) (ξ : ℝ) :
    ‖𝓕 (test (d f)) ξ‖ = |2*π*ξ| * ‖𝓕 (test f) ξ‖ := by
  have ht : (inner ℝ · (1:ℝ)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (1:ℝ)).hasTemperateGrowth
  rw [differentiate, SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply ht, Real.inner_apply, mul_one, norm_smul,
    norm_smul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
  norm_num [abs_mul, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_assoc]

theorem energy (f : Line) : moment 2 f = q (d f) := by
  have h := plancherel (d f)
  simp_rw [momentum, mul_pow] at h
  rw [moment, h, Real.sqrt_sq (q_nonneg _)]

/-- The middle moment is bounded by the geometric mean of the outer two. -/
theorem middle (f : Line) : moment 1 f ^ 2 ≤ q f * q (d f) := by
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    ((𝓕 (test f)).memLp _ volume) ((𝓕 (test (d f))).memLp _ volume)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, plancherel, Real.sqrt_sq (q_nonneg _)] at h
  unfold moment
  rw [Real.sq_sqrt (integral_nonneg (fun _ ↦ by positivity))]
  refine le_trans (le_of_eq ?_) h
  apply integral_congr_ae
  filter_upwards with ξ
  rw [momentum]
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Y : Line →ₗ[ℝ] Module.End ℂ H} {Ω : H}

/-- M is the graph seminorm from the square root of the translation
generator. The two analytic inequalities come from the usual creation
and annihilation bound and the energy of the projected vacuum current. -/
structure Graph (Y : Line →ₗ[ℝ] Module.End ℂ H) (Ω : H) where
  M : H → ℝ
  κ : ℝ
  nonneg : 0 ≤ κ
  ground : M Ω = 0
  field : ∀ f v, ‖Y f v‖ ≤ 2 * (κ * moment 0 f) * M v + (κ * moment 1 f) * ‖v‖
  excited : ∀ f, M (Y f Ω) ≤ κ * moment 2 f

theorem Graph.ordered (e : Graph Y Ω) (unit : ‖Ω‖ = 1) (f g : Line) :
    ‖Y f (Y g Ω)‖ ≤
      2 * (e.κ * q f) * (e.κ * q (d g)) + (e.κ * moment 1 f) * (e.κ * moment 1 g) := by
  have v := e.field g Ω
  rw [e.ground, unit, mul_zero, zero_add, mul_one] at v
  have w := e.excited g
  rw [energy] at w
  refine (e.field f (Y g Ω)).trans ?_
  rw [mass]
  exact add_le_add
    (mul_le_mul_of_nonneg_left w (mul_nonneg (by norm_num) (mul_nonneg e.nonneg (q_nonneg _))))
    (mul_le_mul_of_nonneg_left v (mul_nonneg e.nonneg (moment_nonneg 1 f)))

/-- The actual bilinear commutator on the smooth vacuum vector. -/
def bracket (Y : Line →ₗ[ℝ] Module.End ℂ H) (Ω : H) : Line →ₗ[ℝ] Line →ₗ[ℝ] H :=
  LinearMap.mk₂ ℝ (fun f g ↦ Y f (Y g Ω) - Y g (Y f Ω))
    (by intro f g h; simp only [map_add, LinearMap.add_apply]; abel)
    (by intro c f g; simp only [map_smul, LinearMap.smul_apply, smul_sub, ← Complex.coe_smul])
    (by intro f g h; simp only [map_add, LinearMap.add_apply]; abel)
    (by intro c f g; simp only [map_smul, LinearMap.smul_apply, smul_sub, ← Complex.coe_smul])

/-- The full momentum weights are eliminated here. All later cutoff
and convolution arguments use the ordinary L² test seminorm. -/
theorem estimate (e : Graph Y Ω) (unit : ‖Ω‖ = 1) (f g : Line) :
    ‖bracket Y Ω f g‖ ≤ 3 * e.κ^2 * (q f * q (d g) + q (d f) * q g) := by
  let Q : Line → ℝ := fun u ↦ e.κ * q u
  let a : Line → ℝ := fun u ↦ e.κ * moment 1 u
  have hm (u : Line) : a u ^ 2 ≤ Q u * Q (d u) := by
    unfold a Q
    rw [mul_pow, mul_mul_mul_comm e.κ (q u), ← sq]
    exact mul_le_mul_of_nonneg_left (middle u) (sq_nonneg _)
  have he := CurrentForm.energyBound (C := bracket Y Ω) (Y := fun u v ↦ Y u (Y v Ω))
    (fun u ↦ mul_nonneg e.nonneg (q_nonneg u))
    (fun u ↦ mul_nonneg e.nonneg (moment_nonneg 1 u)) hm
    (e.ordered unit) (fun _ _ ↦ rfl) f g
  exact he.trans_eq (by ring)

end
end AreaAlgebra.CurrentEnergy
