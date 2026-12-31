import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The three-sphere test on translated diamonds

The factorization estimate for the averaging operator is an analytic input.
This file checks the choice of detector radii, perturbation estimates and
conversion to the variance times cost. No regularity of an interpolant is used.
-/

namespace AreaAlgebra.Translated

noncomputable def lapse (r : ℝ) : ℝ := max 0 ((1-r^2)/2)

/-- The chosen signed test cancels affine profiles of radius. -/
theorem affine (a u v : ℝ) :
    (u+v*(1-a))-2*(u+v*(1+a))+(u+v*(1+3*a)) = 0 := by ring

/-- Only the inner sphere senses the unit ball. -/
theorem spheres (a : ℝ) (ha : 0 ≤ a) (hu : a ≤ 1) :
    lapse (1-a) - 2*lapse (1+a) + lapse (1+3*a) = a-a^2/2 := by
  unfold lapse
  rw [max_eq_right (by nlinarith : 0 ≤ (1-(1-a)^2)/2),
      max_eq_left (by nlinarith : (1-(1+a)^2)/2 ≤ 0),
      max_eq_left (by nlinarith : (1-(1+3*a)^2)/2 ≤ 0)]
  ring

/-- Uniform errors enter with the total variation of the signed test. -/
theorem margin (a δ p q r : ℝ) (ha : 0 ≤ a) (hu : a ≤ 1/2) (hd : 16*δ ≤ a)
    (hp : |p - lapse (1-a)| ≤ δ) (hq : |q - lapse (1+a)| ≤ δ)
    (hr : |r - lapse (1+3*a)| ≤ δ) :
    a/2 ≤ p-2*q+r := by
  have h := spheres a ha (by linarith)
  nlinarith only [h, mul_le_mul_of_nonneg_left hu ha, hd, (abs_le.mp hp).1,
    (abs_le.mp hq).2, (abs_le.mp hr).1]

/-- At scale 16 times the combined error, the bilinear bound costs a
factor of order the inverse resolution in the squared norm product. -/
theorem inverse (δ B V J p q r : ℝ) (hd : 0 < δ) (hu : 32*δ ≤ 1)
    (hb : 0 < B) (hv : 0 ≤ V) (hj : 0 ≤ J)
    (hp : |p - lapse (1-16*δ)| ≤ δ) (hq : |q - lapse (1+16*δ)| ≤ δ)
    (hr : |r - lapse (1+3*(16*δ))| ≤ δ)
    (dual : p-2*q+r ≤ B*(16*δ)*Real.sqrt (16*δ)*Real.sqrt (V*J)) :
    1 / (64*B^2*δ) ≤ V*J := by
  have hm := margin (16*δ) δ p q r (by positivity) (by linarith) le_rfl hp hq hr
  have h : 1 ≤ 2*B*Real.sqrt (16*δ)*Real.sqrt (V*J) := by
    apply le_of_mul_le_mul_left _ (show 0 < 16*δ by positivity)
    linarith only [hm, dual]
  have hs := pow_le_pow_left₀ zero_le_one h 2
  rw [one_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)] at hs
  rw [div_le_iff₀ (by positivity)]
  linarith only [hs]

/-- Two bounds on the second difference of the spherical multiplier
combine with the angular averaging estimate on opposite frequency bands. -/
theorem balance (a q K W : ℝ) (ha : 0 < a) (hq : 0 < q) (hk : 0 ≤ K)
    (low : |W| ≤ K*a^2*q) (high : |W| ≤ K/q) :
    |W| / Real.sqrt q ≤ K*a*Real.sqrt a := by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hq), mul_assoc, ← Real.sqrt_mul ha.le]
  rcases le_total (a*q) 1 with h | h
  · have hq' : a*q ≤ Real.sqrt (a*q) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [mul_pos ha hq]
    apply low.trans
    convert mul_le_mul_of_nonneg_left hq' (mul_nonneg hk ha.le) using 1
    ring
  · have hq' : 1 ≤ Real.sqrt (a*q) := Real.one_le_sqrt.mpr h
    apply high.trans
    rw [div_le_iff₀ hq]
    have hb := mul_le_mul_of_nonneg_left h (show 0 ≤ K by assumption)
    have hh := mul_le_mul_of_nonneg_left hq' (show 0 ≤ K*a*q by positivity)
    nlinarith only [hb, hh]

end AreaAlgebra.Translated
