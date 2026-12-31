import AreaAlgebra.CurrentOperator

/-!
# Translation in both Fourier norms

The error after one difference quotient is bounded simultaneously
in the two test norms in the graph inequality. The estimate is global
in momentum, including modes with |t p| larger than one.
-/

open Filter MeasureTheory Real Set Topology
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
namespace AreaAlgebra.CurrentTranslation
open CurrentModes CurrentRemoval CurrentQuadrature CurrentTests
noncomputable section

def move (t : ℝ) : 𝓢(ℝ,ℝ) →L[ℝ] 𝓢(ℝ,ℝ) :=
  SchwartzMap.compCLMOfAntilipschitz ℝ
    (Function.HasTemperateGrowth.id.sub (Function.HasTemperateGrowth.const t))
    (Isometry.antilipschitzWith (show Isometry (fun x : ℝ ↦ x-t) from
      Isometry.of_dist_eq (fun _ _ ↦ dist_sub_right _ _ _)))

theorem evaluate (t : ℝ) (f : 𝓢(ℝ,ℝ)) (x : ℝ) : move t f x = f (x-t) := rfl
theorem compact (t : ℝ) (f : Line) : move t (embed f) = embed (translate t f) := by ext; rfl

theorem phase (t p : ℝ) (f : 𝓢(ℝ,ℝ)) :
    wave (move t f) p = Complex.exp (↑(t*p) * Complex.I) * wave f p := by
  rw [wave_formula, wave_formula, ← integral_const_mul,
    ← integral_add_right_eq_self (fun x ↦ Complex.exp (↑(p*x) * Complex.I) *
      (move t f x : ℂ)) t]
  apply integral_congr_ae
  filter_upwards with x
  rw [evaluate, add_sub_cancel_right, ← mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

theorem taylor (z : ℝ) :
    ‖Complex.exp (↑z * Complex.I) - 1 - ↑z * Complex.I‖ ≤ 3 * ‖z‖^2 := by
  have eq : ‖(z:ℂ) * Complex.I‖ = ‖z‖ := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
  rcases le_or_gt ‖z‖ 1 with h|h
  · have hi := Complex.norm_exp_sub_one_sub_id_le (eq.trans_le h)
    rw [eq] at hi
    nlinarith [sq_nonneg ‖z‖]
  · refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
    rw [Complex.norm_exp_ofReal_mul_I, norm_one, eq]
    nlinarith

def diff := SchwartzMap.derivCLM ℝ ℝ

def error (t : ℝ) (f : 𝓢(ℝ,ℝ)) : 𝓢(ℝ,ℝ) :=
  t⁻¹ • (move t f - f) + diff f

theorem error_wave (t p : ℝ) (ht : t ≠ 0) (f : 𝓢(ℝ,ℝ)) :
    ‖wave (error t f) p‖ ≤ (3 * ‖t‖) * ‖wave (diff (diff f)) p‖ := by
  have he : (error t f).postcompCLM Complex.ofRealCLM =
      ((t:ℂ)⁻¹ • ((move t f).postcompCLM Complex.ofRealCLM - f.postcompCLM Complex.ofRealCLM)) +
      (diff f).postcompCLM Complex.ofRealCLM := by
    ext1 x
    change (↑(t⁻¹ * (move t f x - f x) + diff f x) : ℂ) = _
    push_cast
    rfl
  have eq : wave (error t f) p = (t:ℂ)⁻¹ *
      (Complex.exp (↑(t*p) * Complex.I) - 1 - ↑(t*p) * Complex.I) * wave f p := by
    have hh : wave (error t f) p =
        (t:ℂ)⁻¹ * (wave (move t f) p - wave f p) + wave (diff f) p := by
      unfold wave
      rw [he, FourierTransform.fourier_add, FourierTransform.fourier_smul,
        sub_eq_add_neg, FourierTransform.fourier_add, FourierTransform.fourier_neg]
      rfl
    rw [hh, phase, diff, wave_derivative]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr ht]
    ring
  rw [eq, norm_mul, norm_mul, norm_inv, Complex.norm_real]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (taylor (t*p)) (by positivity)) (norm_nonneg _)) ?_
  simp only [diff, wave_derivative, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real]
  exact le_of_eq (by field_simp [norm_ne_zero_iff.mpr ht])

theorem fourier_error (t : ℝ) (ht : t ≠ 0) (f : 𝓢(ℝ,ℝ)) :
    ‖fourier (error t f)‖ ≤ 3 * ‖t‖ * ‖fourier (diff (diff f))‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(wave_mem (error t f)).coeFn_toLp, (wave_mem (diff (diff f))).coeFn_toLp]
    with p h g
  rw [CurrentRemoval.fourier, CurrentRemoval.fourier, h, g]
  exact error_wave t p ht f

theorem packet_error (t : ℝ) (ht : t ≠ 0) (f : 𝓢(ℝ,ℝ)) :
    ‖realPacket (error t f)‖ ≤ 3 * ‖t‖ * ‖realPacket (diff (diff f))‖ := by
  rw [← CurrentMomentum.includeWave.norm_map, ← CurrentMomentum.includeWave.norm_map
    (realPacket (diff (diff f)))]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [formula (error t f), formula (diff (diff f))] with p h g
  rw [h,g,norm_mul,norm_mul, mul_left_comm (3 * ‖t‖)]
  exact mul_le_mul_of_nonneg_left (error_wave t p ht f) (norm_nonneg _)

end
end AreaAlgebra.CurrentTranslation
