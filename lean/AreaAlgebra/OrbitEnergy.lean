import AreaAlgebra.PulseOptimum
import AreaAlgebra.CurrentCompression
import AreaAlgebra.ChargeExpansion
import Mathlib.Analysis.Normed.Group.Tannery
/-!
# Resolving the complete smooth orbit

Each ordered derivative gives one probe. Only pointwise convergence
against those probes is required for the lower bound. The upper bound
requires separate strong approximants, constructed in Appendix H.
-/

open Filter Topology Set Real
open AreaAlgebra.StressSeries AreaAlgebra.UniformPulses

namespace AreaAlgebra.OrbitEnergy

noncomputable def price (c W : ℝ) : ℝ := π/3 * (c^2/(c-1)) * W

theorem decompose {c : ℝ} (hc : 1 < c) : c^2/(c-1) = c + 1 + 1/(c-1) := by
  have hp := sub_pos.mpr hc
  field_simp
  ring

theorem abovePairs {c : ℝ} (hc : 1 < c) : c + correction c < c^2/(c-1) := by
  rw [decompose hc]
  have h := (bounds (show 0 < c by linarith)).2
  linarith [one_div_pos.mpr (sub_pos.mpr hc)]

/-- The extra contribution beyond the geometric Hessian has a different
inverse-charge coefficient. -/
theorem gapLimit :
    Tendsto (fun c : ℝ ↦ c*(c^2/(c-1)-c-correction c)) atTop
      (𝓝 (242-24*π^2)) := by
  have hz : Tendsto (fun c : ℝ ↦ 1/(c-1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ (-1) tendsto_id)
  have he := (tendsto_const_nhds (x := (1:ℝ)) |>.add hz).add ChargeExpansion.limit
  rw [show 242-24*π^2 = 1+0+ChargeExpansion.mean by unfold ChargeExpansion.mean; ring]
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with c hc
  rw [decompose hc]
  have hp := sub_pos.mpr hc
  field_simp
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem spanLimit {P : Set H} {x : ℕ → H} {u : H}
    (tests : ∀ p ∈ P, Tendsto (fun i ↦ inner ℝ p (x i)) atTop (𝓝 (inner ℝ p u)))
    {y : H} (hy : y ∈ Submodule.span ℝ P) :
    Tendsto (fun i ↦ inner ℝ y (x i)) atTop (𝓝 (inner ℝ y u)) := by
  induction hy using Submodule.span_induction with
  | mem p hp => exact tests p hp
  | zero => simp
  | add y z _ _ h k => simpa only [inner_add_left] using h.add k
  | smul a y _ h => simpa only [real_inner_smul_left] using h.const_mul a

/-- An eventual lower bound also covers sequences with no limit, without
imposing a uniform bound on the measured operator or its energy. -/
theorem lower {P : Set H} {x : ℕ → H} {u : H} {χ : ℕ → ℝ}
    (hu : u ∈ closure (↑(Submodule.span ℝ P) : Set H))
    (tests : ∀ p ∈ P, Tendsto (fun i ↦ inner ℝ p (x i)) atTop (𝓝 (inner ℝ p u)))
    (bound : ∀ n, ‖x n‖^2 ≤ χ n) {b : ℝ} (hb : b < ‖u‖^2) :
    ∀ᶠ n in atTop, b < χ n := by
  obtain ⟨y,hy,h⟩ := Metric.mem_closure_iff.mp hu _ (sqrt_pos.mpr (sub_pos.mpr hb))
  rw [dist_eq_norm] at h
  have hs : ‖u - y‖^2 < ‖u‖^2-b := by
    nlinarith only [h, Real.sq_sqrt (sub_pos.mpr hb).le, norm_nonneg (u-y)]
  rw [norm_sub_sq_real, real_inner_comm] at hs
  have ht := ((spanLimit tests hy).const_mul 2).sub_const (‖y‖^2)
  filter_upwards [ht.eventually_const_lt (show b < 2*inner ℝ y u - ‖y‖^2 by linarith)] with n hn
  have he := sq_nonneg ‖y - x n‖
  rw [norm_sub_sq_real] at he
  linarith [bound n]

/-- From the component norms on the limiting current, and the Hankel
norms for both chiralities, obtain the full energy without a cutoff. -/
theorem energy [CompleteSpace H] {a y : ℕ → H} {M t c W : ℝ} {μ : ℕ → ℝ}
    (hM : 0 < M) (ht : 0 < t) (hc : c = 1 + 12*t^2)
    (parts : ∀ j, ‖a j‖^2 = μ j * M)
    (current : HasSum (fun j ↦ ‖a j‖^2) (M/t^2))
    (radial : ∀ j, ‖y j‖^2 = 2*(c/12)^2*(2*π*μ j)*W)
    (orth : ∀ i j, i ≠ j → inner ℝ (y i) (y j) = 0) :
    HasSum y (∑' j, y j) ∧ ‖∑' j, y j‖^2 = price c W := by
  have hs := CurrentCompression.sumRule hM ht hc parts current
  apply PulseOptimum.orthogonalSum orth
  simp_rw [radial]
  have sum := ((hs.mul_left (2*π)).mul_left (2*(c/12)^2)).mul_right W
  convert sum using 1
  unfold price
  ring

/-- If every finite target is probed and finite target energies have
no upper bound, the costs tend to positive infinity. -/
theorem diverges {χ : ℕ → ℝ} {x u : ℕ → H} {P : ℕ → Set H}
    (span : ∀ k, u k ∈ closure (↑(Submodule.span ℝ (P k)) : Set H))
    (tests : ∀ k, ∀ p ∈ P k,
      Tendsto (fun i ↦ inner ℝ p (x i)) atTop (𝓝 (inner ℝ p (u k))))
    (bound : ∀ n, ‖x n‖^2 ≤ χ n)
    (large : ∀ b : ℝ, ∃ k, b < ‖u k‖^2) :
    Tendsto χ atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨k,hk⟩ := large b
  filter_upwards [lower (span k) (tests k) bound hk] with n hn using hn.le

omit [InnerProductSpace ℝ H] in
/-- Sharpness is separate from the probe argument. -/
theorem realize {x : ℕ → H} {u : H} {χ : ℕ → ℝ} {c W : ℝ}
    (converge : Tendsto x atTop (𝓝 u)) (dilate : ∀ n, χ n = ‖x n‖^2)
    (hu : ‖u‖^2 = price c W) : Tendsto χ atTop (𝓝 (price c W)) := by
  rw [← hu]
  exact (converge.norm.pow 2).congr' (Eventually.of_forall fun n ↦ (dilate n).symm)

/-- The factor multiplying the h-sector mass in N times the raw
level-N Gram coefficient. Use k = h-1. Clipping below zero also
sets contributions with h > N to zero for N positive. -/
noncomputable def factor (N j : ℕ) : ℝ :=
  max 0 (((N:ℝ)-(j+1))/(N+(j+1)))

noncomputable def multiplier (N : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => multiplier N k * factor N k

theorem factorBounds (N j : ℕ) :
    0 ≤ factor N j ∧ factor N j ≤ 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem multiplierBounds (N k : ℕ) :
    0 ≤ multiplier N k ∧ multiplier N k ≤ 1 := by
  induction k with
  | zero => simp [multiplier]
  | succ k ih =>
    rw [multiplier]
    obtain ⟨a,b⟩ := factorBounds N k
    exact ⟨mul_nonneg ih.1 a, (mul_le_of_le_one_right ih.1 b).trans ih.2⟩

theorem multiplierMono (k : ℕ) : Monotone (fun N ↦ multiplier N k) := by
  induction k with
  | zero => exact monotone_const
  | succ k ih =>
    intro i j h
    have hc : (i:ℝ) ≤ j := by exact_mod_cast h
    have hf : factor i k ≤ factor j k := by
      apply max_le_max le_rfl
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show (0:ℝ) ≤ k+1 by positivity)]
    exact mul_le_mul (ih h) hf (factorBounds i k).1 (multiplierBounds j k).1

theorem multiplierLimit (k : ℕ) :
    Tendsto (fun N ↦ multiplier N k) atTop (𝓝 1) := by
  induction k with
  | zero => exact tendsto_const_nhds
  | succ k ih =>
    have hd : Tendsto (fun N : ℕ ↦ (N:ℝ)+(k+1)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hu := (tendsto_const_nhds (x := 2*((k:ℝ)+1))).div_atTop hd
    have he : Tendsto (fun N ↦ factor N k) atTop (𝓝 1) := by
      have hh := (tendsto_const_nhds (x := (0:ℝ))).max (hu.const_sub 1)
      rw [sub_zero, max_eq_right zero_le_one] at hh
      refine hh.congr' (Eventually.of_forall fun N ↦ ?_)
      unfold factor
      congr 1
      field_simp
      ring
    simpa only [one_mul, multiplier] using ih.mul he

theorem gramLimit {c : ℝ} {μ : ℕ → ℝ}
    (mass : HasSum μ (12/(c-1))) (hp : ∀ i, 0 ≤ μ i) (k : ℕ → ℕ) :
    let a := fun N ↦ ∑' i, μ i * multiplier N (k i)
    Monotone a ∧ Tendsto a atTop (𝓝 (12/(c-1))) := by
  have bound (N i : ℕ) : ‖μ i * multiplier N (k i)‖ ≤ μ i := by
    obtain ⟨l,u⟩ := multiplierBounds N (k i)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp i) l)]
    exact mul_le_of_le_one_right (hp i) u
  have hs (N : ℕ) : Summable (fun i ↦ μ i * multiplier N (k i)) :=
    Summable.of_norm_bounded mass.summable (bound N)
  constructor
  · intro i j h
    exact (hs i).tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_left
      (multiplierMono (k n) h) (hp n)) (hs j)
  · rw [← mass.tsum_eq]
    refine tendsto_tsum_of_dominated_convergence (g := μ) mass.summable
      (fun i ↦ ?_) (Eventually.of_forall bound)
    simpa only [mul_one] using (multiplierLimit (k i)).const_mul (μ i)

end AreaAlgebra.OrbitEnergy
