import AreaAlgebra.CurrentSmooth

/-!
# Invariance of the smooth translation domain

The field is initially defined with values in the ambient space only.
A graph limit for the vector and two packet estimates for the test give
the derivative of its orbit. Induction on differentiability then proves
invariance for arbitrary real Schwartz tests.
-/

open Filter Topology
open scoped SchwartzMap ContDiff
namespace AreaAlgebra.CurrentInvariant
open CurrentFock CurrentMomentum CurrentRemoval CurrentOperator CurrentSmooth
open CurrentTranslation
noncomputable section

variable {ι : Type*} {b : HilbertBasis ι ℂ Particle} {a : Flow (Space ι)}

/-- The equality here is the second-quantized translation form. -/
structure Kinetic (b : HilbertBasis ι ℂ Particle) (a : Flow (Space ι)) where
  energy : ∀ x : smooth a, Energy b x.1
  total : ∀ x, (energy x).M^2 = (inner ℂ x.1 (speed a x).1).im

variable (k : Kinetic b a) (f : 𝓢(ℝ,ℝ)) (x : smooth a)

theorem graph : (k.energy x).M ≤ ‖x‖ + ‖speed a x‖ := by
  have le : (k.energy x).M^2 ≤ ‖x‖ * ‖speed a x‖ := by
    rw [k.total]
    exact (Complex.im_le_norm _).trans (norm_inner_le_norm _ _)
  have nn : 0 ≤ (k.energy x).M := Real.sqrt_nonneg _
  apply (sq_le_sq₀ nn (by positivity)).mp
  nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖speed a x‖, sq_nonneg (k.energy x).M]

theorem field_bound : ‖field k.energy f x‖ ≤
    2 * ‖CurrentRemoval.fourier f‖ * (‖x‖ + ‖speed a x‖) + ‖CurrentQuadrature.realPacket f‖ * ‖x‖ :=
  (bound (k.energy x) f).trans (add_le_add
    (mul_le_mul_of_nonneg_left (graph k x) (by positivity)) le_rfl)

theorem limit {v : ℝ → smooth a} (hv : Tendsto v (𝓝[≠] 0) (𝓝 x))
    (hd : Tendsto (fun t ↦ speed a (v t)) (𝓝[≠] 0) (𝓝 (speed a x))) :
    Tendsto (fun t ↦ field k.energy f (v t)) (𝓝[≠] 0) (𝓝 (field k.energy f x)) := by
  have h := (hv.sub (tendsto_const_nhds (x := x))).norm
  have g := (hd.sub (tendsto_const_nhds (x := speed a x))).norm
  have le := ((h.add g).const_mul (2 * ‖CurrentRemoval.fourier f‖)).add
    (h.const_mul ‖CurrentQuadrature.realPacket f‖)
  simp only [sub_self, norm_zero, add_zero, mul_zero] at le
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun t ↦ norm_nonneg _) _ le
  intro t
  simpa only [map_sub] using field_bound k f (v t - x)

theorem error_limit : Tendsto (fun t ↦ field k.energy (CurrentTranslation.error t f)
    (CurrentSmooth.move a t x)) (𝓝[≠] 0) (𝓝 0) := by
  let g := diff (diff f)
  let C := 2 * ‖CurrentRemoval.fourier g‖ * (‖x‖ + ‖speed a x‖) +
    ‖CurrentQuadrature.realPacket g‖ * ‖x‖
  have lim : Tendsto (fun t : ℝ ↦ 3 * ‖t‖ * C) (𝓝[≠] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id (x := 𝓝 (0:ℝ)))
    simpa using ((h.norm.const_mul 3).mul_const C)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ lim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ne : t ≠ 0 := ht
  have h := field_bound k (CurrentTranslation.error t f) (CurrentSmooth.move a t x)
  simp only [commute, LinearIsometry.norm_map] at h
  refine h.trans ?_
  unfold C g
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (fourier_error t ne f)
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ ‖x‖ + ‖speed a x‖))
    (mul_le_mul_of_nonneg_right (packet_error t ne f) (norm_nonneg x))) ?_
  exact le_of_eq (by ring)

/-- Translation covariance before the invariance result. The right
side is a vector in the ambient space. -/
def Covariant (k : Kinetic b a) : Prop :=
  ∀ t f x, a.U t (field k.energy f x) =
    field k.energy (CurrentTranslation.move t f) (CurrentSmooth.move a t x)

variable (cov : Covariant k)
include cov

theorem derivative :
    HasDerivAt (fun t ↦ a.U t (field k.energy f x))
      (field k.energy f (speed a x) - field k.energy (diff f) x) 0 := by
  have h := limit k f _ (slope_limit a x) (slope_graph a x)
  have w : Tendsto (fun t ↦ speed a (CurrentSmooth.move a t x))
      (𝓝[≠] 0) (𝓝 (speed a x)) := by
    simp_rw [commute]
    exact moving a _
  have g := limit k (diff f) x (moving a x) w
  have z := (h.sub g).add (error_limit k f x)
  rw [add_zero] at z
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  refine z.congr' (Eventually.of_forall fun t ↦ ?_)
  simp only [zero_add,a.zero]
  rw [cov t f x]
  simp only [CurrentSmooth.slope, CurrentTranslation.error, map_add, map_sub,
    LinearMap.add_apply, LinearMap.sub_apply, map_smul, LinearMap.smul_apply]
  rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  simp only [map_sub, smul_sub]
  have alg (u v w y : Space ι) :
      t⁻¹ • (u - v) - w + (t⁻¹ • y - t⁻¹ • u + w) = t⁻¹ • y - t⁻¹ • v := by
    rw [smul_sub]
    abel
  exact alg (field k.energy f (CurrentSmooth.move a t x)) (field k.energy f x)
    (field k.energy (diff f) (CurrentSmooth.move a t x))
    (field k.energy (CurrentTranslation.move t f) (CurrentSmooth.move a t x))

theorem invariant : field k.energy f x ∈ smooth a := by
  change ContDiff ℝ ∞ (fun t ↦ a.U t (field k.energy f x))
  rw [contDiff_infty]
  intro n
  induction n generalizing f x with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact a.continuous _
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    have hd := along a (derivative k f x cov)
    refine ⟨fun t ↦ (hd t).differentiableAt, by simp, ?_⟩
    rw [funext fun t ↦ (hd t).deriv]
    simp only [map_sub]
    exact (ih f (speed a x)).sub (ih (diff f) x)

def domain (cov : Covariant k) : Invariant b (smooth a) :=
  ⟨k.energy, fun f x ↦ invariant k f x cov⟩

end
end AreaAlgebra.CurrentInvariant
