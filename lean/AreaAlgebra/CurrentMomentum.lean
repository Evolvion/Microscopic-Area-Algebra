import AreaAlgebra.CurrentCoefficient

/-!
# The positive-momentum Hilbert space

Use Lebesgue measure dp and extend wave functions by zero. The affine
maps below are defined on equivalence classes. Rescaling of null sets,
the square-root Jacobian and surjectivity are proved explicitly.
-/

open Filter MeasureTheory MeasureTheory.Measure Real Set Topology
namespace AreaAlgebra.CurrentMomentum
open CurrentAffine
noncomputable section

def positive : Submodule ℂ Wave where
  carrier := {u | ∀ᵐ p : ℝ, p ≤ 0 → u p = 0}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with p hp _
    exact hp
  add_mem' := by
    intro x y hx hy
    filter_upwards [hx,hy,Lp.coeFn_add x y] with p ha hb he h
    rw [he, Pi.add_apply, ha h, hb h, zero_add]
  smul_mem' := by
    intro c x hx
    filter_upwards [hx,Lp.coeFn_smul c x] with p ha he h
    rw [he, Pi.smul_apply, ha h, smul_zero]

abbrev Particle := ↥positive

theorem closed : IsClosed (↑positive : Set Wave) := by
  apply IsSeqClosed.isClosed
  intro x y hx lim
  obtain ⟨n,_,ae⟩ := (tendstoInMeasure_of_tendsto_Lp lim).exists_seq_tendsto_ae
  have hz : ∀ᵐ p : ℝ, ∀ k, p ≤ 0 → x (n k) p = 0 :=
    ae_all_iff.mpr (fun k ↦ hx (n k))
  filter_upwards [hz,ae] with p hp ht h
  exact tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds
    (Eventually.of_forall fun k ↦ hp k h)

instance : CompleteSpace Particle := closed.completeSpace_coe

def includeWave : Particle →ₗᵢ[ℂ] Wave := positive.subtypeₗᵢ

theorem square (x : Wave) : ‖x‖^2 = ∫ p, ‖x p‖^2 := by
  apply Complex.ofReal_injective
  have h (z : ℂ) : inner ℂ z z = ↑(‖z‖^2) := by simp
  have g : inner ℂ x x = ↑(‖x‖^2) := by simp
  rw [← g, L2.inner_def, ← integral_complex_ofReal]
  exact integral_congr_ae (Eventually.of_forall fun p ↦ h (x p))

structure Change where
  a : ℝ
  pos : 0 < a
  t : ℝ

variable (s : Change)

theorem Change.rescale :
    QuasiMeasurePreserving (fun p ↦ s.a*p) (volume : Measure ℝ) volume :=
  ⟨measurable_const.mul measurable_id, by
    rw [Real.map_volume_mul_left s.pos.ne']
    exact smul_absolutelyContinuous⟩

def Change.factor (p : ℝ) : ℂ :=
  Complex.exp (↑(s.t*p) * Complex.I) * (√s.a : ℂ)

theorem Change.size (p : ℝ) : ‖s.factor p‖ = √s.a := by
  rw [factor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

def Change.shift (x : Particle) (p : ℝ) : ℂ := s.factor p * (x.1 (s.a*p))

theorem Change.mem (x : Particle) : MemLp (s.shift x) 2 := by
  have hs : MemLp (⇑x.1) 2 (map (fun p ↦ s.a*p) volume) := by
    rw [Real.map_volume_mul_left s.pos.ne']
    exact (Lp.memLp x.1).smul_measure ENNReal.ofReal_ne_top
  have hz := hs.comp_of_map (measurable_const.mul measurable_id).aemeasurable
  have hm : Measurable s.factor := by unfold factor; fun_prop
  apply (hz.const_smul (√s.a : ℂ)).congr_norm
  · exact (hm.mul ((Lp.stronglyMeasurable x.1).measurable.comp
      (measurable_const.mul measurable_id))).aestronglyMeasurable
  · filter_upwards with p
    rw [Pi.smul_apply, Function.comp_apply, shift, norm_mul, s.size, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

def Change.act (x : Particle) : Particle :=
  ⟨(s.mem x).toLp _, by
    filter_upwards [(s.mem x).coeFn_toLp, s.rescale.ae x.2] with p he h hp
    rw [he, shift, h (mul_nonpos_of_nonneg_of_nonpos s.pos.le hp), mul_zero]⟩

theorem Change.formula (x : Particle) :
    ∀ᵐ p : ℝ, (s.act x).1 p = s.factor p * x.1 (s.a*p) :=
  (s.mem x).coeFn_toLp

theorem Change.norm (x : Particle) : ‖s.act x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖(s.act x).1‖^2 = ‖x.1‖^2
  rw [square, square]
  calc
    _ = ∫ p, s.a * ‖x.1 (s.a*p)‖^2 := by
      apply integral_congr_ae
      filter_upwards [s.formula x] with p hp
      rw [hp, norm_mul, s.size, mul_pow, Real.sq_sqrt s.pos.le]
    _ = _ := by
      rw [integral_const_mul, Measure.integral_comp_mul_left (fun p ↦ ‖x.1 p‖^2) s.a,
        smul_eq_mul, abs_inv, abs_of_pos s.pos, mul_inv_cancel_left₀ s.pos.ne']

def Change.isometry : Particle →ₗᵢ[ℂ] Particle where
  toFun := s.act
  map_add' x y := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [s.formula (x+y), s.formula x, s.formula y,
      s.rescale.ae (Lp.coeFn_add x.1 y.1), Lp.coeFn_add (s.act x).1 (s.act y).1]
      with p h a b c d
    change (s.act (x+y)).1 p = ((s.act x).1 + (s.act y).1) p
    rw [h,d,Pi.add_apply,a,b,Submodule.coe_add,c,Pi.add_apply,mul_add]
  map_smul' z x := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [s.formula (z • x), s.formula x,
      s.rescale.ae (Lp.coeFn_smul z x.1), Lp.coeFn_smul z (s.act x).1] with p h a c d
    change (s.act (z • x)).1 p = (z • (s.act x).1) p
    rw [h,d,Pi.smul_apply,a,Submodule.coe_smul_of_tower,c,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  norm_map' := s.norm

def Change.reverse : Change := ⟨s.a⁻¹, inv_pos.mpr s.pos, -s.t/s.a⟩

theorem Change.inverse (x : Particle) : s.act (s.reverse.act x) = x := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [s.formula (s.reverse.act x), s.rescale.ae (s.reverse.formula x)] with p ha hb
  rw [ha, hb, ← mul_assoc]
  have drop : s.reverse.a * (s.a*p) = p := inv_mul_cancel_left₀ s.pos.ne' _
  have phase : s.reverse.t * (s.a*p) = -(s.t*p) := by
    change -s.t/s.a * (s.a*p) = _
    field_simp [s.pos.ne']
  have coeff : s.factor p * s.reverse.factor (s.a*p) = 1 := by
    unfold factor
    rw [phase, Complex.ofReal_neg, neg_mul, Complex.exp_neg]
    change _ * (_ * (√s.a⁻¹ : ℂ)) = _
    rw [Real.sqrt_inv, Complex.ofReal_inv]
    field_simp [Complex.exp_ne_zero, Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr s.pos).ne']
  rw [drop, coeff, one_mul]

def action (s : Change) : Particle ≃ₗᵢ[ℂ] Particle :=
  LinearIsometryEquiv.ofSurjective s.isometry fun x ↦ ⟨s.reverse.act x, s.inverse x⟩

theorem acts (a : ℝ) (ha : 0 < a) (t : ℝ) :
    ∃ s : Change, ∀ x : Particle, ∀ᵐ p : ℝ, 0 < p →
      includeWave (action s x) p = Complex.exp (↑(t*p) * Complex.I) * (√a : ℂ) *
        includeWave x (a*p) := by
  let u := Change.mk a ha t
  exact ⟨u, fun x ↦ (u.formula x).mono fun _ h _ ↦ h⟩

/-- The irreducibility theorem applied to actual positive-momentum L². -/
theorem irreducible : CurrentLevel.Irreducible action :=
  CurrentAffine.irreducible (Data.ofAction includeWave (fun x ↦ x.2) acts)

end
end AreaAlgebra.CurrentMomentum
