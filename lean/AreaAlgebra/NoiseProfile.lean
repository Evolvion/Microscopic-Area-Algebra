import AreaAlgebra.VacuumNoise
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Optimizing the radial probability density

Here the inputs from the paper are the Legendre differential equation,
the cosine expansion of logarithmic energy, orthogonality under uniform
angle and the resulting per-weight integral estimates. The summation
of the profile correction only uses finite total mass.
-/

open Filter Topology Real Finset
namespace AreaAlgebra.NoiseProfile

/-- Decompose the weight-one kernel into a common large logarithm,
the centered interval energy and a term uniformly small in the band. -/
theorem coordinate {d t s : ℝ} (hd : 0 < d) (hne : t ≠ s)
    (h : 0 < 1-d*(t+s)/2) :
    log (((1-d*t)+(1-d*s))/|(1-d*t)-(1-d*s)|) =
      log (8/d) - log (4*|t-s|) + log (1-d*(t+s)/2) := by
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
  rw [← log_div (by positivity) (by positivity), ← log_mul (by positivity) h.ne',
    show (1-d*t)-(1-d*s) = -(d*(t-s)) by ring, abs_neg, abs_mul, abs_of_pos hd]
  congr 1
  field_simp
  ring

/-- Legendre's differential equation after X = coth(q), with
X' = 1-X². In particular positivity of the kernel gives convexity. -/
theorem curvature {X g : ℝ → ℝ} {q h : ℝ}
    (hx : HasDerivAt X (1-X q^2) q)
    (hg : HasDerivAt g (deriv g (X q)) (X q))
    (ode : (X q^2-1)*deriv g (X q) + 2*X q*g (X q) = h) :
    HasDerivAt (fun t ↦ (1-X t^2)*g (X t)) ((X q^2-1)*h) q := by
  have d := ((hx.pow 2).const_sub 1).mul (hg.comp q hx)
  convert d using 1
  · rfl
  rw [← ode, Function.comp_apply, Pi.pow_apply]
  ring

/-- A nonnegative cosine energy controls every individual cosine
moment. The vanishing moments select the arcsine law in the paper. -/
theorem modeBound {E : ℝ} {m : ℕ → ℝ}
    (modes : HasSum (fun i ↦ 2*(m i)^2/((i:ℝ)+1)) E) (i : ℕ) :
    (m i)^2 ≤ E * (((i:ℝ)+1)/2) := by
  have h := modes.summable.le_tsum i (fun j _ ↦ by positivity)
  rw [modes.tsum_eq, div_le_iff₀ (by positivity)] at h
  linarith

theorem momentsVanish {E : ℕ → ℝ} {m : ℕ → ℕ → ℝ}
    (modes : ∀ n, HasSum (fun i ↦ 2*(m n i)^2/((i:ℝ)+1)) (E n))
    (h : Tendsto E atTop (𝓝 0)) (i : ℕ) :
    Tendsto (fun n ↦ m n i) atTop (𝓝 0) := by
  have hh : Tendsto (fun n ↦ (m n i)^2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ modeBound (modes n) i) ?_
    simpa using h.mul_const (((i:ℝ)+1)/2)
  apply (tendsto_zero_iff_abs_tendsto_zero (f := fun n ↦ m n i)).mpr
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hh.sqrt

/-- Orthogonality under uniform angle leaves one inverse square per
positive mode in the second moment of the log kernel. -/
theorem cosineSquare {a : ℕ → ℕ → ℝ}
    (orth : ∀ i j, a i j = if i = j then 1/2 else 0) (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range n,
      4*(a i j)^2/(((i:ℝ)+1)*(j+1))) =
      ∑ i ∈ range n, 1/((i:ℝ)+1)^2 := by
  refine sum_congr rfl fun i hi ↦ ?_
  rw [sum_eq_single_of_mem i hi]
  · rw [orth, ite_eq_left rfl]
    ring
  · intro j _ hj
    rw [orth, ite_eq_right (Ne.symm hj)]
    simp

theorem secondMoment : HasSum (fun i : ℕ ↦ 1/((i:ℝ)+1)^2) (π^2/6) := by
  have h := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1:ℝ)/(n:ℝ)^2) 1).mpr hasSum_zeta_two
  simpa using h

/-- The gap over the single-argument answer converges to the mean
log energy times total mass, also with infinitely many weights. -/
theorem profileGap {μ : ℕ → ℝ} {δ : ℕ → ℕ → ℝ} {M R C : ℝ}
    (mass : HasSum μ M) (hp : ∀ i, 0 ≤ μ i)
    (fixed : ∀ i, Tendsto (fun n ↦ δ n i) atTop (𝓝 R))
    (bound : ∀ᶠ n in atTop, ∀ i, |δ n i| ≤ C) :
    Tendsto (fun n ↦ ∑' i, μ i * δ n i) atTop (𝓝 (M*R)) := by
  rw [← mass.tsum_eq, ← tsum_mul_right]
  refine tendsto_tsum_of_dominated_convergence (f := fun n i ↦ μ i * δ n i)
    (g := fun i ↦ μ i * R) (mass.summable.mul_right C) (fun i ↦ (fixed i).const_mul _) ?_
  filter_upwards [bound] with n hn
  intro i
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp i)]
  exact mul_le_mul_of_nonneg_left (hn i) (hp i)

/-- The first weight suffices to force small energy from a small
excess after summing the other nonnegative tangent contributions. -/
theorem forceEnergy {δ a : ℕ → ℝ} {R C : ℝ}
    (h : HasSum δ C) (hr : 0 ≤ R) (ha : ∀ i, 0 ≤ a i)
    (support : ∀ i, a i * R ≤ δ i) :
    a 0 * R ≤ C := by
  rw [← h.tsum_eq]
  exact (support 0).trans (h.summable.le_tsum 0 fun i _ ↦
    (mul_nonneg (ha i) hr).trans (support i))

/-- The expansion after integration, with Λ the band logarithm,
r the mean centered interaction and s its second moment. -/
theorem unitExpansion (L r s z : ℝ) :
    (L^2+2*L*r+s)/27 + 2*π^2*(L+r)/81 - 2*z/9 =
      (L^2/27 + 2*π^2*L/81 - 2*z/9) + (2*L/27 + 2*π^2/81)*r + s/27 := by ring

theorem unitConstant (L z : ℝ) :
    (L^2+2*L*0+π^2/6)/27 + 2*π^2*(L+0)/81 - 2*z/9 =
      L^2/27 + 2*π^2*L/81 + π^2/162 - 2*z/9 := by ring

/-- An upper bound of constant order for the excess at unit charge
forces the first moment to vanish. -/
theorem unitNear {R S L : ℕ → ℝ} {C : ℝ}
    (hr : ∀ n, 0 ≤ R n) (hs : ∀ n, 0 ≤ S n)
    (large : Tendsto L atTop atTop)
    (excess : ∀ᶠ n in atTop, (2*L n/27 + 2*π^2/81)*R n + S n/27 ≤ C) :
    Tendsto R atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall hr) ?_
    ((tendsto_const_nhds (x := 27*C/2)).div_atTop large)
  filter_upwards [excess, large.eventually (eventually_gt_atTop 0)] with n hn hl
  rw [le_div_iff₀ hl]
  linarith [hs n, mul_nonneg (sq_nonneg π) (hr n)]

end AreaAlgebra.NoiseProfile
