import AreaAlgebra.EnergyCap
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Weighted vacuum trace for the local detector

The tensor projection, the polynomial inverse estimates and the Fourier
bounds are analytic inputs in Theorem 20. The results here check the
angular coefficient, the two positive matrix comparisons, the cost of
inverting the cutoff mass matrix and the sum over polynomial degrees.
-/

open Matrix Real
open scoped MatrixOrder

namespace AreaAlgebra.EnergyTrace

/-- On each retained harmonic the trace-free Hessian has squared
coefficient L(L−2)/2. The angular inverse removes this growth. -/
theorem angular (L : ℝ) (h : 2 < L) :
    L*(L-2)/2 * (1/(2*√(L*(L-2))))^2 = 1/8 := by
  have ha : 0 < L*(L-2) := mul_pos (by linarith) (by linarith)
  rw [div_pow, mul_pow, sq_sqrt ha.le]
  have hL : L ≠ 0 := by linarith
  have hL' : L-2 ≠ 0 := by linarith
  field_simp
  ring

/-- The diagonal of the covariance in the detector basis consists
of the individual variances. -/
theorem weightedTrace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A S : Matrix ι ι ℝ) (w : ι → ℝ) :
    ∑ i, w i * (Aᴴ * S * A) i i = trace ((A * diagonal w * Aᴴ) * S) := by
  rw [Matrix.mul_assoc (A * diagonal w) Aᴴ S, Matrix.mul_assoc A (diagonal w),
    trace_mul_comm A, Matrix.mul_assoc (diagonal w)]
  simp [trace, Matrix.diagonal_mul]

/-- Positivity of the trace of the product needs no commutation. -/
theorem productNonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D S : Matrix ι ι ℝ} (hd : D.PosSemidef) (hs : S.PosSemidef) :
    0 ≤ trace (D*S) := by
  obtain ⟨A,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hd.nonneg
  have h := (hs.mul_mul_conjTranspose_same A).trace_nonneg
  rwa [trace_mul_cycle, ← star_eq_conjTranspose] at h

theorem traceMono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D S D' S' : Matrix ι ι ℝ} (hd : D.PosSemidef) (hs : S.PosSemidef)
    (h₁ : D ≤ D') (h₂ : S ≤ S') : trace (D*S) ≤ trace (D'*S') := by
  have hx := productNonneg (sub_nonneg.mpr h₁).posSemidef hs
  have hy := productNonneg (hd.nonneg.trans h₁).posSemidef (sub_nonneg.mpr h₂).posSemidef
  rw [sub_mul, trace_sub] at hx
  rw [mul_sub, trace_sub] at hy
  exact (sub_nonneg.mp hx).trans (sub_nonneg.mp hy)

/-- Mass correction on a single eigenvalue. -/
theorem inverseMass (x : ℝ) (hl : 1/2 ≤ x) (hu : x ≤ 1) :
    (x⁻¹-1)^2 ≤ 4*(1-x) := by
  have hp : 0 < x := by linarith
  have hb : (x⁻¹-1)^2 = (1-x)^2 / x^2 := by field_simp
  rw [hb, div_le_iff₀ (by positivity)]
  have he : 1 ≤ 4*x^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hu)]

theorem correction {ι : Type*} (s : Finset ι) (m : ι → ℝ) (n C : ℝ)
    (hm : ∀ i ∈ s, 1/2 ≤ m i ∧ m i ≤ 1)
    (hcollar : ∑ i ∈ s, (1-m i) ≤ C*n^2) :
    ∑ i ∈ s, ((m i)⁻¹-1)^2 ≤ 4*C*n^2 := by
  have h := Finset.sum_le_sum (s := s) (fun i hi ↦
    inverseMass (m i) (hm i hi).1 (hm i hi).2)
  rw [← Finset.mul_sum] at h
  linarith only [h,hcollar]

/-- Below the last two degrees the cost per vector is linear.
The two exceptional degrees only have quadratic multiplicity. -/
theorem degreeSum {ι : Type*} (bulk top : Finset ι) (f : ι → ℝ)
    (n B T b t : ℝ) (hn : 0 ≤ n) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hB : (bulk.card:ℝ) ≤ B*n^3) (hT : (top.card:ℝ) ≤ T*n^2)
    (hf : ∀ i ∈ bulk, f i ≤ b*n) (hg : ∀ i ∈ top, f i ≤ t*n^2) :
    (∑ i ∈ bulk, f i) + (∑ i ∈ top, f i) ≤ (B*b+T*t)*n^4 := by
  have h₁ := bulk.sum_le_card_nsmul f (b*n) hf
  have h₂ := top.sum_le_card_nsmul f (t*n^2) hg
  rw [nsmul_eq_mul] at h₁ h₂
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hB (mul_nonneg hb hn),
    mul_le_mul_of_nonneg_right hT (mul_nonneg ht (sq_nonneg n))]

/-- Combine low-frequency Bessel, the high-frequency mass bound,
the degree sum and the inverse-mass correction. Fixed constants and
tower multiplicities may be absorbed into the six input estimates. -/
theorem variance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A S D' S' : Matrix ι ι ℝ) (w : ι → ℝ)
    (hd : (A * diagonal w * Aᴴ).PosSemidef) (hs : S.PosSemidef)
    (h₁ : A * diagonal w * Aᴴ ≤ D') (h₂ : S ≤ S')
    (n low mass direct err L M B H C : ℝ) (hn : 0 < n) (hh : 0 ≤ H)
    (hl : low ≤ L*n^2) (hm : mass ≤ M*n^3)
    (hb : direct ≤ B*n^4) (he : err ≤ 4*C*n^2)
    (htr : trace (D'*S') ≤ n^2*(low+mass/n) + 2*(direct+H*n^2*err)) :
    ∑ i, w i * (Aᴴ * S * A) i i ≤ (L+M+2*B+8*H*C)*n^4 := by
  rw [weightedTrace]
  refine ((traceMono hd hs h₁ h₂).trans htr).trans ?_
  have hdiv : mass/n ≤ M*n^2 := by rw [div_le_iff₀ hn]; linarith only [hm]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hl hdiv) (sq_nonneg n),
    hb, mul_le_mul_of_nonneg_left he (mul_nonneg hh (sq_nonneg n))]

/-- Return from the polynomial degree to the resolution parameter. -/
theorem resolution {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι)
    (x : ι → E) (w : ι → ℝ) (n L C D : ℝ) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hn : 0 ≤ n) (hL : n ≤ 3*L) (hw : ∑ i ∈ s, w i ≤ C*n^4)
    (hx : ∀ i ∈ s, ‖x i‖ ≤ D*w i) :
    ‖∑ i ∈ s, x i‖ ≤ 81*C*D*L^4 := by
  refine (EnergyCap.rangePower s x w n C D hd hw hx).trans ?_
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hL 4) (mul_nonneg hc hd)
  linarith only [h]

end AreaAlgebra.EnergyTrace
