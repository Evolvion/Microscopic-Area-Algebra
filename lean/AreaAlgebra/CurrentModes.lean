import AreaAlgebra.CurrentTests
import AreaAlgebra.CurrentCCR
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Schwartz smearings from compact tests

Multiply the real and imaginary parts of a Schwartz test by a fixed
smooth bump evaluated at x/(n+1). The explicit approximation converges
in the first Sobolev norm. An energy estimate on each fixed domain
vector then suffices for convergence of both field smearings. The
formal adjoint follows from symmetry on compact real tests.
-/

open Filter MeasureTheory Topology Set
open scoped ContDiff FourierTransform

namespace AreaAlgebra.CurrentModes
open CurrentTests CurrentCCR

noncomputable section

/-- View the compactly supported test as a Schwartz function. -/
def embed (u : Line) : SchwartzMap ℝ ℝ := u.hasCompactSupport.toSchwartzMap u.contDiff

/-- The bump is one on [-1,1] and vanishes outside [-2,2]. -/
def bump : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩

def χ : Line := ⟨bump,bump.contDiff,bump.hasCompactSupport,subset_univ _⟩

theorem χ_zero : χ 0 = 1 :=
  bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)

theorem χ_range (x : ℝ) : |χ x - 1| ≤ 1 := by
  have hp : 0 ≤ χ x := bump.nonneg
  have hl : χ x ≤ 1 := bump.le_one
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The scaled bump is compactly supported since the scale is nonzero. -/
def cut (f : SchwartzMap ℝ ℝ) (n : ℕ) : Line :=
  let c : ℝ → ℝ := fun x ↦ χ (scale n * x)
  let hc : HasCompactSupport c :=
    χ.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft₀ _ (scale_pos n).ne')
  ⟨c * (f : ℝ → ℝ), (χ.contDiff.comp (contDiff_const.mul contDiff_id)).mul (f.smooth ⊤),
    hc.mul_right, subset_univ _⟩

def error (f : SchwartzMap ℝ ℝ) (n : ℕ) := embed (cut f n) - f

theorem error_apply (f : SchwartzMap ℝ ℝ) (n : ℕ) (x : ℝ) :
    error f n x = (χ (scale n * x) - 1) * f x := by
  rw [sub_mul, one_mul]
  rfl

/-- The derivative of the bump brings down a factor 1/(n+1). -/
theorem error_deriv (f : SchwartzMap ℝ ℝ) (n : ℕ) (x : ℝ) :
    deriv (error f n) x =
      (scale n * d χ (scale n * x)) * f x + (χ (scale n * x) - 1) * deriv f x := by
  have hc : HasDerivAt (fun y ↦ scale n * y) (scale n) x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (scale n)
  have he := ((hasDeriv χ (scale n * x)).comp x hc).sub_const 1
  rw [show ⇑(error f n) = fun y ↦ (χ (scale n * y) - 1) * f y from funext (error_apply f n)]
  rw [mul_comm (scale n) (d χ _)]
  exact (he.mul (f.hasDerivAt x)).deriv

/-- The squared H¹ norm on the line. -/
def energy (f : SchwartzMap ℝ ℝ) : ℝ := ∫ x, f x ^ 2 + deriv f x ^ 2

theorem pointwise (f : SchwartzMap ℝ ℝ) (x : ℝ) :
    Tendsto (fun n ↦ error f n x ^ 2 + deriv (error f n) x ^ 2) atTop (𝓝 0) := by
  have h : Tendsto (fun n ↦ scale n * x) atTop (𝓝 0) := by
    simpa only [zero_mul] using narrow.mul_const x
  have hc : Tendsto (fun n ↦ χ (scale n * x) - 1) atTop (𝓝 0) := by
    have hc := ((χ.continuous.tendsto 0).comp h).sub_const 1
    rwa [χ_zero, sub_self] at hc
  have hd := narrow.mul (((d χ).continuous.tendsto 0).comp h)
  rw [zero_mul] at hd
  simp only [error_apply, error_deriv]
  simpa only [Function.comp_apply, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero] using
    ((hc.mul_const (f x)).pow 2).add
      (((hd.mul_const (f x)).add (hc.mul_const (deriv f x))).pow 2)

theorem dominated (f : SchwartzMap ℝ ℝ) {M : ℝ} (hM : ∀ x, ‖d χ x‖ ≤ M)
    (n : ℕ) (x : ℝ) :
    ‖error f n x ^ 2 + deriv (error f n) x ^ 2‖ ≤
      f x ^ 2 + 2 * (M^2 * f x^2 + deriv f x^2) := by
  have small : scale n ≤ 1 := one_div_le_one_div_of_le zero_lt_one
    (le_add_of_nonneg_left (Nat.cast_nonneg n)) |>.trans_eq (one_div_one)
  have hs : |scale n * d χ (scale n * x)| ≤ M := by
    rw [abs_mul, abs_of_pos (scale_pos n)]
    exact (mul_le_of_le_one_left (abs_nonneg _) small).trans (hM _)
  have bound {a b : ℝ} (h : |a| ≤ b) (y : ℝ) : (a*y)^2 ≤ b^2 * y^2 := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans h)).mpr h
  have negligible (y : ℝ) : ((χ (scale n * x) - 1) * y)^2 ≤ y^2 := by
    simpa only [one_pow, one_mul] using bound (χ_range (scale n * x)) y
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), error_apply, error_deriv]
  exact add_le_add (negligible _) (add_sq_le.trans
    (mul_le_mul_of_nonneg_left (add_le_add (bound hs _) (negligible _)) (by norm_num)))

/-- The error tends to zero in H¹ for every real Schwartz function. -/
theorem energyLimit (f : SchwartzMap ℝ ℝ) :
    Tendsto (fun n ↦ energy (error f n)) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := (d χ).continuous.bounded_above_of_compact_support (d χ).hasCompactSupport
  let D := SchwartzMap.derivCLM ℝ ℝ
  have hf : Integrable (fun x ↦ f x ^ 2) := (f.memLp 2).integrable_sq
  have hd : Integrable (fun x ↦ deriv f x ^ 2) := by
    simpa only [D, SchwartzMap.derivCLM_apply] using ((D f).memLp 2 volume).integrable_sq
  have hh : (∫ _ : ℝ, (0 : ℝ)) = 0 := integral_zero _ _
  rw [← hh]
  refine tendsto_integral_of_dominated_convergence
    (fun x ↦ f x ^ 2 + 2 * (M^2 * f x^2 + deriv f x^2)) ?_
    (hf.add (((hf.const_mul (M^2)).add hd).const_mul 2)) ?_ ?_
  · intro n
    exact (((error f n).continuous.pow 2).add
      ((D (error f n)).continuous.pow 2)).aestronglyMeasurable
  · intro n
    exact Eventually.of_forall (dominated f hM n)
  · exact Eventually.of_forall (pointwise f)

section Extension

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Y : Line →ₗ[ℝ] Module.End ℂ H} {J : SchwartzMap ℝ ℝ →ₗ[ℝ] Module.End ℂ H}

/-- The real Schwartz field agrees with the compact field. Its energy
estimate may depend on the vector being tested. There is no bounded
operator norm assumption on the invariant domain. -/
structure Extension (Y : Line →ₗ[ℝ] Module.End ℂ H)
    (J : SchwartzMap ℝ ℝ →ₗ[ℝ] Module.End ℂ H) : Prop where
  agree : ∀ u, J (embed u) = Y u
  bound : ∀ v, ∃ M : ℝ, ∀ f, ‖J f v‖^2 ≤ M * energy f

/-- Apply the field estimate to the difference after cutting off.
This step takes place entirely in the possibly incomplete domain. -/
theorem Extension.limit (ext : Extension Y J) (f : SchwartzMap ℝ ℝ) (v : H) :
    Tendsto (fun n ↦ Y (cut f n) v) atTop (𝓝 (J f v)) := by
  obtain ⟨M,hM⟩ := ext.bound v
  have lim := (energyLimit f).const_mul M
  rw [mul_zero] at lim
  have h := squeeze_zero (fun n ↦ sq_nonneg ‖J (error f n) v‖)
    (fun n ↦ hM (error f n)) lim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, error, map_sub, ext.agree,
    LinearMap.sub_apply] using h.sqrt

/-- The extension is uniquely determined by the compact field. -/
theorem Extension.unique {J' : SchwartzMap ℝ ℝ →ₗ[ℝ] Module.End ℂ H}
    (ext : Extension Y J) (ext' : Extension Y J') : J = J' := by
  ext f v
  exact tendsto_nhds_unique (ext.limit f v) (ext'.limit f v)

/-- Symmetry of a compact real smearing passes to the limit by taking
matrix elements with two fixed domain vectors. -/
theorem Extension.symmetry (ext : Extension Y J) (sym : ∀ u, Adj (Y u) (Y u))
    (f : SchwartzMap ℝ ℝ) : Adj (J f) (J f) := by
  intro x y
  exact tendsto_nhds_unique_of_eventuallyEq
    ((ext.limit f x).inner (tendsto_const_nhds (x := y)))
    ((tendsto_const_nhds (x := x)).inner (ext.limit f y))
    (Eventually.of_forall fun n ↦ sym (cut f n) x y)

/-- The complex field is the complex-linear extension of the two real
smearings. The negative-frequency partner uses the conjugate test. -/
def smear (J : SchwartzMap ℝ ℝ →ₗ[ℝ] Module.End ℂ H) (f : SchwartzMap ℝ ℂ) :
    Module.End ℂ H :=
  J (f.postcompCLM Complex.reCLM) + Complex.I • J (f.postcompCLM Complex.imCLM)

def conjugate (f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  f.postcompCLM Complex.conjCLE.toContinuousLinearMap

theorem Extension.adjoint (ext : Extension Y J) (sym : ∀ u, Adj (Y u) (Y u))
    (f : SchwartzMap ℝ ℂ) : Adj (smear J f) (smear J (conjugate f)) := by
  intro x y
  have hre : (conjugate f).postcompCLM Complex.reCLM = f.postcompCLM Complex.reCLM := by
    ext z
    exact Complex.conj_re (f z)
  have him : (conjugate f).postcompCLM Complex.imCLM = -f.postcompCLM Complex.imCLM := by
    ext z
    exact Complex.conj_im (f z)
  unfold smear
  rw [hre, him, map_neg]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, inner_neg_right, ext.symmetry sym _ x y,
    Complex.conj_I, neg_mul, mul_neg]

/-- Use a common cutoff for the real and imaginary parts. Both compact
smearings are in the complex linear span of the real field. -/
theorem Extension.approx (ext : Extension Y J) (f : SchwartzMap ℝ ℂ) :
    Approx Y (smear J f) := by
  let a := f.postcompCLM Complex.reCLM
  let b := f.postcompCLM Complex.imCLM
  let S := Submodule.span ℂ (range (Y : Line → Module.End ℂ H))
  refine ⟨fun n ↦ Y (cut a n) + Complex.I • Y (cut b n), ?_, ?_⟩
  · intro n
    have mem (u : Line) : Y u ∈ S := Submodule.subset_span (mem_range_self u)
    exact S.add_mem (mem _) (S.smul_mem Complex.I (mem _))
  · intro v
    exact (ext.limit a v).add ((ext.limit b v).const_smul Complex.I)

/-- Supply compact approximations and adjunction for any family of
Schwartz smearings. The positive-frequency condition enters later,
through annihilation of the vacuum in `CurrentCCR.Modes.field`. -/
def modes (ext : Extension Y J) (sym : ∀ u, Adj (Y u) (Y u))
    (ψ : F → SchwartzMap ℝ ℂ) : Modes Y F where
  C f := smear J (ψ f)
  A f := smear J (conjugate (ψ f))
  adj f := ext.adjoint sym (ψ f)
  pos f := ext.approx (ψ f)
  neg f := ext.approx (conjugate (ψ f))

end Extension

section Fourier

open Real

/-- The paper uses positive exponential and angular frequency p.
Mathlib's Fourier variable is therefore -p/(2π). -/
def wave (f : SchwartzMap ℝ ℝ) (p : ℝ) : ℂ :=
  𝓕 (f.postcompCLM Complex.ofRealCLM) (p / (-2 * π))

theorem wave_formula (f : SchwartzMap ℝ ℝ) (p : ℝ) :
    wave f p = ∫ x, Complex.exp (↑(p*x) * Complex.I) * (f x : ℂ) := by
  unfold wave
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [show -2 * π * x * (p / (-2 * π)) = p*x by field_simp [Real.pi_ne_zero]]
  rfl

theorem wave_integrable (f : SchwartzMap ℝ ℝ) :
    Integrable (fun p ↦ ‖wave f p‖^2) := by
  let g := f.postcompCLM Complex.ofRealCLM
  exact ((𝓕 g).memLp 2 volume).norm.integrable_sq.comp_div
    (R := -2 * π) (mul_ne_zero (by norm_num) Real.pi_ne_zero)

theorem plancherel (f : SchwartzMap ℝ ℝ) :
    (∫ p, ‖wave f p‖^2) = 2 * π * ∫ x, f x^2 := by
  let g := f.postcompCLM Complex.ofRealCLM
  have hn : |(-2:ℝ) * π| = 2 * π := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    norm_num
  have h := Measure.integral_comp_div (fun p ↦ ‖𝓕 g p‖^2) (-2 * π)
  rw [hn, smul_eq_mul, SchwartzMap.integral_norm_sq_fourier] at h
  refine h.trans ?_
  simp only [g, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- Fourier transformation turns a real derivative into multiplication
by -ip in the convention of the current algebra. -/
theorem wave_derivative (f : SchwartzMap ℝ ℝ) (p : ℝ) :
    wave (SchwartzMap.derivCLM ℝ ℝ f) p = (-Complex.I * p) * wave f p := by
  let g := f.postcompCLM Complex.ofRealCLM
  let h := (SchwartzMap.derivCLM ℝ ℝ f).postcompCLM Complex.ofRealCLM
  have he : ⇑h = deriv g := by
    funext x
    exact (f.hasDerivAt x).ofReal_comp.deriv.symm
  have hi : Integrable (deriv g) := he ▸ h.integrable
  change 𝓕 h (p / (-2 * π)) = (-Complex.I * p) * 𝓕 g (p / (-2 * π))
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, he,
    Real.fourier_deriv g.integrable g.differentiable hi]
  simp only [smul_eq_mul]
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- Both terms in the current energy estimate are controlled by the
same H¹ norm. The positive half-line term is bounded before integrating
by p ≤ 1 + p². -/
theorem moments (f : SchwartzMap ℝ ℝ) :
    (∫ p, ‖wave f p‖^2) ≤ 2 * π * energy f ∧
    (∫ p in Ioi (0 : ℝ), p * ‖wave f p‖^2) ≤ 2 * π * energy f := by
  let g := SchwartzMap.derivCLM ℝ ℝ f
  let U := fun p ↦ ‖wave f p‖^2 + ‖wave g p‖^2
  have iu : Integrable U := (wave_integrable f).add (wave_integrable g)
  have nonneg : 0 ≤ᵐ[volume] U := Eventually.of_forall fun _ ↦ add_nonneg
    (sq_nonneg _) (sq_nonneg _)
  have tot : (∫ p, U p) = 2 * π * energy f := by
    unfold U energy
    rw [integral_add (wave_integrable f) (wave_integrable g), plancherel, plancherel,
      ← mul_add, ← integral_add (f.memLp 2 volume).integrable_sq (g.memLp 2 volume).integrable_sq]
    simp only [g, SchwartzMap.derivCLM_apply]
  rw [← tot]
  constructor
  · exact integral_mono (wave_integrable f) iu fun p ↦ le_add_of_nonneg_right (sq_nonneg _)
  · refine le_trans ?_ (setIntegral_le_integral (s := Ioi (0:ℝ)) iu nonneg)
    refine integral_mono_of_nonneg ?_ iu.integrableOn ?_
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with p hp
      exact mul_nonneg (mem_Ioi.mp hp).le (sq_nonneg _)
    · filter_upwards with p
      change p * ‖wave f p‖^2 ≤ ‖wave f p‖^2 + ‖wave g p‖^2
      unfold g
      rw [wave_derivative, norm_mul, norm_mul, norm_neg, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have h : p ≤ 1 + p^2 := by nlinarith [sq_nonneg (p-1)]
      simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right h (sq_nonneg ‖wave f p‖)

end Fourier

section Estimate

open Real
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Y : Line →ₗ[ℝ] Module.End ℂ H} {J : SchwartzMap ℝ ℝ →ₗ[ℝ] Module.End ℂ H}

/-- The two Fourier terms of the current bound. The constants for each
vector can absorb projection and any fixed field normalization. -/
def FourierBound (J : SchwartzMap ℝ ℝ →ₗ[ℝ] Module.End ℂ H) : Prop :=
  ∀ v, ∃ A B : ℝ, ∀ f, ‖J f v‖ ≤
    A * √(∫ p, ‖wave f p‖^2) + B * √(∫ p in Ioi (0 : ℝ), p * ‖wave f p‖^2)

/-- The Fourier estimate gives the fixed-vector estimate used for
strong convergence. No regularity of the limiting field is assumed. -/
theorem Extension.ofFourier (agree : ∀ u, J (embed u) = Y u)
    (bound : FourierBound J) : Extension Y J := by
  refine ⟨agree, fun v ↦ ?_⟩
  obtain ⟨A,B,h⟩ := bound v
  refine ⟨2 * (A^2 + B^2) * (2 * π), fun f ↦ ?_⟩
  have ha : 0 ≤ ∫ p, ‖wave f p‖^2 := integral_nonneg (fun _ ↦ sq_nonneg _)
  have hb : 0 ≤ ∫ p in Ioi (0 : ℝ), p * ‖wave f p‖^2 := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with p hp
    exact mul_nonneg (mem_Ioi.mp hp).le (sq_nonneg _)
  obtain ⟨h₁,h₂⟩ := moments f
  refine ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (h f))).mpr
    (h f)).trans (add_sq_le.trans ?_)
  rw [mul_pow A, mul_pow B, Real.sq_sqrt ha, Real.sq_sqrt hb]
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (sq_nonneg A))
    (mul_le_mul_of_nonneg_left h₂ (sq_nonneg B))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end Estimate

section Normalization

variable {H E F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Y : E → Module.End ℂ H} {X : Module.End ℂ H}

theorem scaleApprox (r : ℝ) (h : Approx Y X) : Approx Y (r • X) := by
  obtain ⟨x,mem,lim⟩ := h
  refine ⟨fun n ↦ r • x n, fun n ↦ ?_, fun v ↦ (lim v).const_smul r⟩
  change r • x n ∈ Submodule.span ℂ (range Y)
  rw [← Complex.coe_smul]
  exact Submodule.smul_mem _ _ (mem n)

/-- Apply the inverse square root of the compressed level, or any
other real factor. The approximants still lie in the span of the
original unscaled compact field. -/
def scaled (m : Modes Y F) (r : ℝ) : Modes Y F where
  C f := r • m.C f
  A f := r • m.A f
  adj f x y := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, ← Complex.coe_smul, ← Complex.coe_smul,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, m.adj f x y]
  pos f := scaleApprox r (m.pos f)
  neg f := scaleApprox r (m.neg f)

end Normalization

end
end AreaAlgebra.CurrentModes
