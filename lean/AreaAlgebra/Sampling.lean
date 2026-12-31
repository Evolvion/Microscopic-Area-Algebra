import AreaAlgebra.Recovery
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A finite-amplitude test

The inputs are a one-sided variational inequality of Bernstein form for a
single measured observable, the recovery error, and the geometric signal.
The optimization allows zero entropy and zero variance. The sample weights,
the measured relative entropy inequality and the field model are external.
-/

namespace AreaAlgebra.Sampling

/-- Put u = v/(1+bv) in the moment bound to eliminate the pole. -/
theorem optimize (d r t b : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (test : ∀ u : ℝ, 0 < u → b*u < 1 →
      u*d ≤ t^2/2 + u^2*r^2/(2*(1-b*u))) :
    d ≤ r*t + b*t^2/2 := by
  by_cases hn : d - b*t^2/2 ≤ 0
  · linarith [mul_nonneg hr ht]
  have hq : (d-b*t^2/2)^2 ≤ t^2*r^2 := by
    refine Recovery.quadratic _ _ _ (sq_nonneg r) ?_
    intro v
    rcases le_or_gt v 0 with hv|hv
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_not_ge hn))
        (by positivity)
    have hp : 0 < 1+b*v := by positivity
    have hu : b*(v/(1+b*v)) < 1 := by
      rw [← mul_div_assoc, div_lt_iff₀ hp]
      linarith
    have h := test (v/(1+b*v)) (by positivity) hu
    rw [show 1-b*(v/(1+b*v))=1/(1+b*v) by field_simp; ring] at h
    field_simp at h
    linarith only [h]
  rw [← mul_pow] at hq
  linarith [le_of_sq_le_sq hq (mul_nonneg ht hr)]

/-- Work with the measured change x and the recovered change y, both
before division by the signal scale τ. Use a single test of their difference. -/
theorem finiteTest (x y τ B D σ j η L : ℝ) (ht : 0 < τ) (hb : 0 ≤ B)
    (hs : 0 ≤ σ) (hj : 0 ≤ j)
    (signal : 1/(3*L) ≤ 640*η + 80*Real.exp (-(L/32)) + 10*x/τ)
    (recovered : y ≤ 64*B*D)
    (variational : ∀ u : ℝ, 0 < u → (128*B/3)*u < 1 →
      u*(x-y) ≤ (τ*j)^2/2 + u^2*(σ+64*B*Real.sqrt D)^2/(2*(1-(128*B/3)*u))) :
    1/(3*L) ≤ 640*(η+B*D/τ) + 80*Real.exp (-(L/32)) +
      (10*σ+640*B*Real.sqrt D)*j + (640/3)*B*τ*j^2 := by
  have bound := optimize (x-y) (σ+64*B*Real.sqrt D) (τ*j) (128*B/3)
    (by positivity) (by positivity) (by positivity) variational
  have hx : 10*x/τ ≤ 640*(B*D/τ)+(10*σ+640*B*Real.sqrt D)*j+(640/3)*B*τ*j^2 := by
    field_simp
    linarith only [bound,recovered]
  linarith only [signal,hx]

/-- At scale 1024 a finite signal is possible only above the stated
dimensionless product. The three numerical budgets are independent inputs. -/
theorem exampleCost (e r b m : ℝ) (hm : 0 ≤ m)
    (he : e ≤ 1/10^7) (hr : r ≤ 1/10^8) (hb : b ≤ 1/10^11)
    (h : 1/(3*1024) ≤ 640*e + 80*Real.exp (-32) + 640*r*m + 640/3*b*m^2) :
    1600 < m^2 := by
  have he32 : (27/10 : ℝ)^32 ≤ Real.exp 32 := by
    rw [show Real.exp 32 = (Real.exp 1)^32 by
      simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 32]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  have hsmall : Real.exp (-32) ≤ 1/10^13 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith only [he32]
  by_contra! h2
  have h1 : m ≤ 40 := by nlinarith
  linarith only [h,he,hsmall,h1,h2,mul_le_mul_of_nonneg_right hr hm,
    mul_le_mul_of_nonneg_right hb (sq_nonneg m)]

end AreaAlgebra.Sampling
