import AreaAlgebra.Sampling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Signed spatial probes with compact time support

The transform of the averaging law, the spectral representation and the
numeric Bernstein coefficient lists are external. The companion exact
arithmetic checks the list enclosures. Here we pass from such an enclosure
to a uniform bound, handle the cone and verify the finite-state budgets.
-/

open Real

namespace AreaAlgebra.ConeTest

/-- After omitting the zero position, clipping can only raise a positive
contribution. The time moment is subtracted using the *sum* of the weights. -/
theorem signedSignal {ι : Type*} (s : Finset ι) (w d g : ι → ℝ)
    (u v : ℝ) (hu : u ≤ v) (hw : 0 ≤ ∑ i ∈ s, w i)
    (hg : ∀ i ∈ s, d i - u ≤ g i)
    (hn : ∀ i ∈ s, w i < 0 → g i = d i - u) :
    (∑ i ∈ s, w i * (d i - v))/20 ≤ (∑ i ∈ s, w i * g i)/20 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑ i ∈ s, w i * (d i - u) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left hu hw) _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      rcases lt_or_ge (w i) 0 with h|h
      · rw [hn i hi h]
      exact mul_le_mul_of_nonneg_left (hg i hi) h

/-- Weighted errors stay below the calibration tolerance for probes of
absolute mass at most one. -/
theorem calibration {ι : Type*} (s : Finset ι) (w f g : ι → ℝ)
    (e : ℝ) (he : 0 ≤ e) (hw : ∑ i ∈ s, |w i| ≤ 1)
    (hf : ∀ i ∈ s, |f i - g i| ≤ e) :
    |(∑ i ∈ s, w i*f i) - ∑ i ∈ s, w i*g i| ≤ e := by
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ s, |w i| * e := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (hf i hi) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hw he

/-- Nonnegative Bernstein basis on any subinterval. Allow the residual
between the analytic multiplier and the polynomial tested there. -/
theorem enclosure {ι : Type*} (s : Finset ι) (a c : ι → ℝ) (v : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hs : ∑ i ∈ s, a i = 1)
    (hc : ∀ i ∈ s, |c i| ≤ 1049/1000)
    (hv : |v - ∑ i ∈ s, a i*c i| ≤ 1/1000) :
    |v| ≤ 21/20 := by
  have bound : |∑ i ∈ s, a i*c i| ≤ 1049/1000 := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i ∈ s, a i * (1049/1000) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, abs_of_nonneg (ha i hi)]
        exact mul_le_mul_of_nonneg_left (hc i hi) (ha i hi)
      _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
  linarith only [bound,hv,abs_sub_abs_le_abs_sub v (∑ i ∈ s, a i*c i)]

/-- On the double cone the largest admissible time multiplier at a
given spatial frequency occurs at the threshold or in the cosine band. -/
theorem cone (z ω b p : ℝ) (hz : 0 ≤ z) (hω : z ≤ ω)
    (hp : |p| ≤ 1)
    (hcert : z ≤ b → |p * cosh (√(b^2-z^2))| ≤ 21/20) :
    |p * (if ω ≤ b then cosh (√(b^2-ω^2)) else cos (√(ω^2-b^2))) / cosh b|
        ≤ 21/(20*cosh b) := by
  rw [abs_div, abs_of_pos (cosh_pos _), show 21/(20*cosh b) = 21/20 / cosh b by ring]
  apply div_le_div_of_nonneg_right _ (cosh_pos _).le
  split_ifs with h
  · have hh : cosh (√(b^2-ω^2)) ≤ cosh (√(b^2-z^2)) := by
      apply Real.cosh_le_cosh.mpr
      rw [abs_of_nonneg (sqrt_nonneg _), abs_of_nonneg (sqrt_nonneg _)]
      exact sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ hz hω 2) _)
    apply le_trans _ (hcert (hω.trans h))
    rw [abs_mul, abs_mul, abs_of_pos (cosh_pos _), abs_of_pos (cosh_pos _)]
    exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)
  · rw [abs_mul]
    exact (mul_le_mul hp (abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans (by norm_num)

/-- A finite-amplitude test with a signed sum of absolute mass at most
one. The variance is taken on this sum and the states may be imperfect. -/
theorem finite (x y τ B D σ j η S : ℝ) (ht : 0 < τ) (hb : 0 ≤ B)
    (hs : 0 ≤ σ) (hj : 0 ≤ j) (signal : S ≤ η + x/τ) (recovered : y ≤ B*D)
    (variational : ∀ u : ℝ, 0 < u → (2*B/3)*u < 1 →
      u*(x-y) ≤ (τ*j)^2/2 + u^2*(σ+B*Real.sqrt D)^2/(2*(1-(2*B/3)*u))) :
    S ≤ η+B*D/τ + (σ+B*Real.sqrt D)*j + (1/3)*B*τ*j^2 := by
  have bound := Sampling.optimize (x-y) (σ+B*Real.sqrt D) (τ*j) (2*B/3)
    (by positivity) (by positivity) (by positivity) variational
  have hx : x/τ ≤ B*D/τ+(σ+B*Real.sqrt D)*j+(1/3)*B*τ*j^2 := by
    field_simp
    linarith only [bound,recovered]
  linarith only [signal,hx]

/-- Three instantaneous readings. Here r and b are the two budgets
after dividing by the vacuum deviation and variance respectively. -/
theorem three (e r b m : ℝ) (hm : 0 ≤ m) (he : e ≤ 1/10^3)
    (hr : r ≤ 1/10^4) (hb : b ≤ 1/10^7)
    (h : 7/1280 ≤ e + r*m + b*m^2/3) : 1600 < m^2 := by
  by_contra! h2
  have h1 : m ≤ 40 := by nlinarith
  linarith only [h,he,h1,h2,mul_le_mul_of_nonneg_right hr hm,
    mul_le_mul_of_nonneg_right hb (sq_nonneg m)]

/-- Thirteen averaged positions, using the signal from the b=13 row. -/
theorem averaged (e r b m : ℝ) (hm : 0 ≤ m) (he : e ≤ 2/10^4)
    (hr : r ≤ 5/10^6) (hb : b ≤ 1/10^7)
    (h : 226/10^6 ≤ e + r*m + b*m^2/3) : 25 < m^2 := by
  by_contra! h2
  have h1 : m ≤ 5 := by nlinarith
  linarith only [h,he,h1,h2,mul_le_mul_of_nonneg_right hr hm,
    mul_le_mul_of_nonneg_right hb (sq_nonneg m)]

/-- Exact rational signal for the last row after clearing the common
denominator in s - s²/2 - 1/(32b), at s=x/400 and b=25. The zero
position is omitted, but its absolute weight is included in the mass. -/
theorem signal25 :
    (1043 : ℝ)/10^7 < (
      (42333588047367) * (800*5 - 5^2 - 400) +
      (-13469444678794) * (800*13 - 13^2 - 400) +
      (4772381380376) * (800*24 - 24^2 - 400) +
      (-2662232270791) * (800*34 - 34^2 - 400) +
      (1479125002149) * (800*44 - 44^2 - 400) +
      (-920624069213) * (800*55 - 55^2 - 400) +
      (482089342140) * (800*64 - 64^2 - 400) +
      (184335329694) * (800*65 - 65^2 - 400) +
      (-487024503794) * (800*74 - 74^2 - 400) +
      (395850612933) * (800*82 - 82^2 - 400) +
      (-292923176811) * (800*89 - 89^2 - 400) +
      (219576737548) * (800*95 - 95^2 - 400) +
      (-231836744803) * (800*99 - 99^2 - 400) +
      (133053549185) * (800*100 - 100^2 - 400)) /
      (6400000 * 100000000000004) := by
  norm_num

/-- The strongest row in Table I. Only the signal lower bound and
the uniform spectral test are inputs. Here m is the square root of VJ. -/
theorem tableCost (η m : ℝ) (hm : 0 ≤ m) (he : η ≤ 1/10000)
    (h : 1043/10^7 ≤ η + 21/(20*cosh 25)*m) :
    2*10^10 < m^2 := by
  have hl : (2718/1000 : ℝ)^25 ≤ exp 25 := by
    rw [show exp 25 = (exp 1)^25 by
      simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 25]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  have hx : 35000000000 < cosh 25 := by
    rw [Real.cosh_eq]
    linarith only [hl, exp_pos (-(25:ℝ))]
  have hh : 21/(20*cosh 25) ≤ 21/(20*35000000000) := by
    gcongr
  have h1 : 142000 ≤ m := by linarith only [h, he, mul_le_mul_of_nonneg_right hh hm]
  nlinarith only [h1]

end AreaAlgebra.ConeTest
