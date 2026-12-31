import AreaAlgebra.CurrentSmearing
import AreaAlgebra.CurrentQuadrature

/-!
# One-particle removal and the energy form

For each remaining occupation m, the removed particle is a vector rₘ in
L²(dp). Its coefficient at i is √(mᵢ+1) x(m+eᵢ). This vector exists
even when x has infinite expected particle number. Finite energy means
that the family √p rₘ is square summable in the one-particle norm.
-/

open Filter MeasureTheory Real Set Topology
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
namespace AreaAlgebra.CurrentRemoval
open CurrentFock CurrentMomentum CurrentQuadrature CurrentModes
noncomputable section

variable {ι : Type*} (b : HilbertBasis ι ℂ Particle) (x : Space ι)

/-- Each row is square summable, without any domain assumption. -/
theorem row_mem (m : Occ ι) : Memℓp (fun i ↦ down i x m) 2 := by
  have inj : Function.Injective (fun i ↦ m + unit i) := by
    intro i j h
    exact Finsupp.single_left_injective (one_ne_zero : (1:ℕ) ≠ 0) (add_left_cancel h)
  rw [CurrentFinite.mem]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) ?_
    (((CurrentTruncation.square x).summable.comp_injective inj).mul_left
      ((↑(Finsupp.degree m : ℕ) : ℝ) + 1))
  intro i
  simp only [Function.comp_apply, down_apply, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity : 0 ≤ (_:ℕ) + (1:ℝ))]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact add_le_add_left (Nat.cast_le.mpr (Finsupp.le_degree i m)) _

def row (m : Occ ι) : Particle := b.repr.symm ⟨_, row_mem x m⟩

theorem row_coord (m : Occ ι) (i : ι) : b.repr (row b x m) i = down i x m := by
  rw [row, LinearIsometryEquiv.apply_symm_apply]

/-- This is the form domain of second quantization of p. -/
structure Energy (b : HilbertBasis ι ℂ Particle) (x : Space ι) where
  w : Occ ι → CurrentAffine.Wave
  weight : ∀ m, ∀ᵐ p : ℝ, w m p = (√p : ℂ) * includeWave (row b x m) p
  finite : Summable fun m ↦ ‖w m‖^2

variable {b x} (e : Energy b x) (f : 𝓢(ℝ,ℝ))

def Energy.M (e : Energy b x) := √(∑' m, ‖e.w m‖^2)

theorem Energy.squared (e : Energy b x) : e.M^2 = ∑' m, ‖e.w m‖^2 :=
  Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)

theorem wave_mem (f : 𝓢(ℝ,ℝ)) : MemLp (wave f) 2 := by
  have h : Continuous (wave f) :=
    (𝓕 (f.postcompCLM Complex.ofRealCLM)).continuous.comp
      (continuous_id.div_const (-2 * π))
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mpr (wave_integrable f)

def fourier (f : 𝓢(ℝ,ℝ)) : CurrentAffine.Wave := (wave_mem f).toLp _

theorem fourier_norm : ‖fourier f‖ = √(∫ p, ‖wave f p‖^2) := by
  conv_lhs => rw [← Real.sqrt_sq (norm_nonneg _), CurrentMomentum.square]
  apply congrArg Real.sqrt
  exact integral_congr_ae (by filter_upwards [(wave_mem f).coeFn_toLp] with p hp; rw [fourier,hp])

theorem packet_norm : ‖realPacket f‖ = √(∫ p in Ioi (0 : ℝ), p * ‖wave f p‖^2) := by
  conv_lhs => rw [← Real.sqrt_sq (norm_nonneg _), ← includeWave.norm_map, CurrentMomentum.square]
  rw [← integral_indicator measurableSet_Ioi]
  apply congrArg Real.sqrt
  apply integral_congr_ae
  filter_upwards [formula f] with p hp
  rw [hp]
  change ‖CurrentPacket.smearing f p‖^2 = _
  rw [CurrentPacket.size]
  by_cases h : 0 < p
  · rw [indicator_of_mem (mem_Ioi.mpr h), max_eq_left h.le]
  · rw [indicator_of_notMem (fun hx ↦ h (mem_Ioi.mp hx)), max_eq_right (not_lt.mp h), zero_mul]

theorem removed (m : Occ ι) :
    HasSum (fun i ↦ conj (b.repr (realPacket f) i) * down i x m)
      (inner ℂ (realPacket f) (row b x m)) := by
  have h := lp.hasSum_inner (𝕜 := ℂ) (b.repr (realPacket f)) (b.repr (row b x m))
  rw [b.repr.inner_map_map] at h
  simp only [row_coord, RCLike.inner_apply'] at h
  exact h

theorem Energy.pairing (e : Energy b x) (f : 𝓢(ℝ,ℝ)) (m : Occ ι) :
    inner ℂ (realPacket f) (row b x m) = inner ℂ (fourier f) (e.w m) := by
  rw [← includeWave.inner_map_map, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [formula f, (wave_mem f).coeFn_toLp, e.weight m] with p h g w
  rw [h, fourier, g, w, RCLike.inner_apply', RCLike.inner_apply', map_mul, Complex.conj_ofReal]
  ring

theorem Energy.estimate (e : Energy b x) (f : 𝓢(ℝ,ℝ)) (S : Finset (Occ ι)) :
    ∑ m ∈ S, ‖inner ℂ (realPacket f) (row b x m)‖^2 ≤ (‖fourier f‖ * e.M)^2 := by
  rw [mul_pow, e.squared]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (e.finite.sum_le_tsum S
    (fun _ _ ↦ sq_nonneg _)) (sq_nonneg _))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m _
  rw [e.pairing, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

end
end AreaAlgebra.CurrentRemoval
