import AreaAlgebra.CurrentMomentum

/-!
# Real current packets on the positive momentum space

The map f ↦ √p times the Fourier transform with positive exponential
has the norm and antisymmetric pairing in the paper. Testing the
derivative packet against the original real smearing detects every
nonzero compactly supported test.
-/

open Filter MeasureTheory MeasureTheory.Measure Real Set Topology
open scoped FourierTransform
namespace AreaAlgebra.CurrentPacket
open CurrentCoefficient CurrentModes CurrentTests CurrentMomentum
noncomputable section

def smearing (f : SchwartzMap ℝ ℝ) (p : ℝ) : ℂ := (√p : ℂ) * wave f p

theorem size (f : SchwartzMap ℝ ℝ) (p : ℝ) :
    ‖smearing f p‖^2 = max p 0 * ‖wave f p‖^2 := by
  rw [smearing, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt']

theorem continuous (f : SchwartzMap ℝ ℝ) : Continuous (smearing f) := by
  have hc : Continuous (wave f) :=
    (𝓕 (f.postcompCLM Complex.ofRealCLM)).continuous.comp
      (continuous_id.div_const (-2 * π))
  exact (Complex.continuous_ofReal.comp Real.continuous_sqrt).mul hc

theorem finite (f : SchwartzMap ℝ ℝ) : MemLp (smearing f) 2 := by
  apply (memLp_two_iff_integrable_sq_norm (continuous f).aestronglyMeasurable).mpr
  let g := SchwartzMap.derivCLM ℝ ℝ f
  refine ((wave_integrable f).add (wave_integrable g)).mono'
    ((continuous f).norm.pow 2).aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (sq_nonneg _), size, Pi.add_apply]
  unfold g
  rw [wave_derivative, norm_mul, norm_mul, norm_neg, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have h : max p 0 ≤ 1 + p^2 := max_le (by nlinarith [sq_nonneg (p-1)]) (by positivity)
  simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right h
    (sq_nonneg ‖wave f p‖)

def current (f : Line) : Particle :=
  ⟨(finite (embed f)).toLp _, by
    filter_upwards [(finite (embed f)).coeFn_toLp] with p h hp
    rw [h, smearing, Real.sqrt_eq_zero_of_nonpos hp, Complex.ofReal_zero, zero_mul]⟩

theorem formula (f : Line) : ∀ᵐ p : ℝ, includeWave (current f) p = packet f p :=
  (finite (embed f)).coeFn_toLp

theorem norm (f : Line) :
    ‖current f‖^2 = ∫ p in Ioi (0 : ℝ), p * ‖wave (embed f) p‖^2 := by
  rw [← includeWave.norm_map (current f), square, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [formula f] with p hp
  rw [hp]
  change ‖smearing (embed f) p‖^2 = _
  rw [size]
  by_cases h : 0 < p
  · rw [indicator_of_mem (mem_Ioi.mpr h), max_eq_left h.le]
  · rw [indicator_of_notMem (fun hx ↦ h (mem_Ioi.mp hx)), max_eq_right (not_lt.mp h), zero_mul]

theorem centralTerm (f g : Line) :
    inner ℂ (current f) (current g) - inner ℂ (current g) (current f) =
      2 * π * Complex.I * (∫ x, f x * d g x : ℝ) := by
  rw [← includeWave.inner_map_map, ← includeWave.inner_map_map (current g) (current f)]
  exact central f g _ _ (formula f) (formula g)

theorem derivative (f : Line) (hf : f ≠ 0) : ∃ x, d f x ≠ 0 := by
  by_contra! h
  obtain ⟨b,hb⟩ := f.hasCompactSupport.isCompact.bddAbove
  have zero : f (b+1) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ (lt_add_one b).not_ge (hb h))
  have eq := is_const_of_deriv_eq_zero (f.contDiff.differentiable (by simp))
    (fun x ↦ (d_apply f x).symm.trans (h x))
  exact hf (TestFunction.ext fun x ↦ (eq x (b+1)).trans zero)

/-- Positivity of the linear stress component is independent of the
stress sector and of the value of its projection. -/
theorem signal (f : Line) (hf : f ≠ 0) : current (d f) ≠ 0 := by
  obtain ⟨x,hx⟩ := derivative f hf
  have pos : 0 < ∫ y, d f y * d f y :=
    integral_pos_of_integrable_nonneg_nonzero ((d f).continuous.mul (d f).continuous)
      (CurrentTests.integrable (d f * d f)) (fun y ↦ mul_self_nonneg _) (mul_ne_zero hx hx)
  intro h
  have bad := centralTerm (d f) f
  rw [h, inner_zero_left, inner_zero_right, sub_zero] at bad
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr pos.ne')) bad.symm

theorem nontrivial : Nontrivial Particle := by
  obtain ⟨f,_,h⟩ := plateau {0} isCompact_singleton
  have hn : f ≠ 0 := by
    intro he
    have hh := h 0 rfl
    rw [he] at hh
    exact zero_ne_one hh
  exact ⟨current (d f),0,signal f hn⟩

end
end AreaAlgebra.CurrentPacket
