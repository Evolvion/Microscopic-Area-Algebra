import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interpolation across a clipped rim

The real signal bounds below use the cardinal weights from the manuscript.
The contour shift and the Fourier formula for the time law are analytic
inputs. The leakage estimate and the scale optimization do not sample
frequencies. The cost argument also applies to the nested commutator slope.
-/

open Real

namespace AreaAlgebra.Stencil

/-- For nonnegative decreasing differences the alternating sum is nonnegative. -/
theorem alternating (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hdec : ∀ i, d (i+1) ≤ d i) (n : ℕ) :
    0 ≤ ∑ j ∈ Finset.range n, (-1 : ℝ)^j * d j := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp
    | 1 => simpa using hd 0
    | n + 2 =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]
      rcases Nat.even_or_odd n with h|h
      · rw [h.neg_one_pow]
        linarith [ih n (by omega), hdec n]
      · rw [h.neg_one_pow]
        have h1 := ih (n+1) (by omega)
        rw [Finset.sum_range_succ, h.neg_one_pow] at h1
        linarith [hd (n+1)]

/-- Use scaled variables x=m x_*, c=m² c, D_j divided by m.
All decimals stand for exact rational inequalities. -/
theorem corner (x c D₁ D₂ E : ℝ) (hx : 0.523 < x)
    (hc : 0 ≤ c) (hc' : c < 0.454)
    (h1 : D₁ < 0.721) (h2 : 0.327 < D₂)
    (he : x - c*(D₁-D₂/2) ≤ E) : 0.269 < E := by
  have ht := mul_le_mul_of_nonneg_left
    (show D₁ - D₂/2 ≤ 0.721 - 0.327/2 by linarith) hc
  linarith

/-- A negative weight can use the unclipped maximum. A positive weight
pays at most the second time moment divided by two. -/
theorem clipped {ι : Type*} (s : Finset ι) (w d g : ι → ℝ)
    (t : ℝ) (hp : ∑ i ∈ s, max (w i) 0 = 1/2)
    (hg : ∀ i ∈ s, d i - t ≤ g i) (hh : ∀ i ∈ s, g i ≤ d i) :
    (∑ i ∈ s, w i*d i) - t/2 ≤ ∑ i ∈ s, w i*g i := by
  have h : ∑ i ∈ s, (w i*d i - max (w i) 0*t) ≤ ∑ i ∈ s, w i*g i := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rcases le_total (w i) 0 with hw|hw
    · simpa only [max_eq_right hw, zero_mul, sub_zero] using
        (mul_le_mul_of_nonpos_left (hh i hi) hw)
    · rw [max_eq_left hw, ← mul_sub]
      exact mul_le_mul_of_nonneg_left (hg i hi) hw
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp] at h
  linarith only [h]

/-- Divide by total variation and subtract the temporal penalty. -/
theorem signal (m A E S : ℝ) (hm : 0 < m) (ha : 0 < A)
    (ha' : A < 2.16) (he : 0.269 < m*E)
    (hs : E/(80*A)-1/(1280*(13*m/10)) ≤ S) :
    1/(1050*m) < S := by
  refine lt_of_lt_of_le ?_ hs
  field_simp
  linarith only [ha',he]

/-- Compare fifth powers to bound the hyperbolic cosine. -/
theorem contour : cosh (6/5) < 1.82 ∧ exp (-(6/5)) < 1/3 := by
  have h : exp (6/5)^5 = exp 1 ^ 6 := by
    rw [← exp_nat_mul, ← exp_nat_mul]
    norm_num
  have he : 3.3 < exp (6/5) := by
    apply (pow_lt_pow_iff_left₀ (by norm_num) (exp_pos _).le (by decide : 5 ≠ 0)).mp
    rw [h]
    exact lt_trans (by norm_num : (3.3 : ℝ)^5 < 2.718^6)
      (pow_lt_pow_left₀ (by linarith [exp_one_gt_d9] : 2.718 < exp 1)
        (by norm_num) (by decide))
  have hu : exp (6/5) < 3.33 := by
    apply (pow_lt_pow_iff_left₀ (exp_pos _).le (by norm_num) (by decide : 5 ≠ 0)).mp
    rw [h]
    exact lt_trans (pow_lt_pow_left₀
      (by linarith [exp_one_lt_d9] : exp 1 < 2.719) (exp_pos _).le (by decide : 6 ≠ 0))
      (by norm_num)
  have hl : exp (-(6/5)) < 1/3.3 := by
    rw [exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) he
  rw [cosh_eq]
  constructor <;> linarith

/-- Maximization on the semicircle is a completed square. -/
theorem circle (b z a : ℝ) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (hz' : z ≤ b) :
    z*sinh a + √(b^2-z^2) ≤ b*cosh a := by
  have hc : 0 ≤ b^2-z^2 := sub_nonneg.mpr (pow_le_pow_left₀ hz hz' 2)
  have hsq : (z*sinh a + √(b^2-z^2))^2 + (z-√(b^2-z^2)*sinh a)^2 =
      (b*cosh a)^2 := by
    rw [mul_pow b, cosh_sq]
    linear_combination (sinh a ^ 2 + 1) * (Real.sq_sqrt hc)
  have hr := mul_nonneg hb (cosh_pos a).le
  nlinarith only [hr,hsq,sq_nonneg (z-√(b^2-z^2)*sinh a)]

/-- Tail of the Chebyshev expansion including the worst admissible time
multiplier. The contour estimate on each coefficient is an input. -/
theorem leakage (m z p : ℝ) (hm : 0 < m) (hz : 0 ≤ z) (hz' : z ≤ 13*m/10)
    (hp : |p| ≤ 2*exp (z*sinh (6/5)-(2*m+2)*(6/5))/(1-exp (-(6/5)))) :
    |p| * cosh (√((13*m/10)^2-z^2)) ≤ 1 := by
  obtain ⟨hc,he⟩ := contour
  let r := √((13*m/10)^2-z^2)
  have ht : cosh r ≤ exp r := by
    rw [cosh_eq]
    have hr : 0 ≤ r := sqrt_nonneg _
    linarith only [exp_le_exp.mpr (show -r ≤ r by linarith)]
  apply le_trans (mul_le_mul hp ht (cosh_pos _).le ((abs_nonneg _).trans hp))
  rw [div_mul_eq_mul_div, mul_assoc, ← exp_add, div_le_iff₀ (by linarith)]
  have hs : z*sinh (6/5)-(2*m+2)*(6/5)+r ≤ -(6/5) := by
    dsimp [r]
    linarith only [circle (13*m/10) z (6/5) (by positivity) hz hz',
      mul_lt_mul_of_pos_left hc hm, hm]
  linarith only [exp_le_exp.mpr hs,he]

/-- The factor 42 x is absorbed at x=100000 and above. -/
theorem absorb (x m : ℝ) (hx : 100000 ≤ x) (hm : x/1100 < m+1) :
    42*x*exp (x/1000) < exp (13*m/10) := by
  have he : 4200000 < exp 16 := by
    rw [show (16:ℝ) = (16:ℕ)* (1:ℝ) by norm_num, exp_nat_mul]
    exact lt_trans (by norm_num : (4200000:ℝ) < 2.7^16)
      (pow_lt_pow_left₀ (by linarith [exp_one_gt_d9] : (2.7:ℝ) < exp 1)
        (by norm_num) (by decide))
  have ha : x/100000 ≤ exp (13*m/10-x/1000-16) := by
    linarith only [hx,hm,add_one_le_exp (13*m/10-x/1000-16)]
  have hb := mul_lt_mul_of_pos_left he (by linarith : 0 < x/100000)
  have hc := mul_le_mul_of_nonneg_right ha (exp_pos 16).le
  rw [← exp_add, sub_add_cancel, exp_sub] at hc
  rw [← lt_div_iff₀ (exp_pos _)]
  linarith

/-- At each positive tolerance up to 10⁻⁵, choose the integer degree.
The same proof works with V replaced by the nested commutator slope. -/
theorem exponential (η V J : ℝ) (he : 0 < η) (hs : η ≤ 1/100000)
    (hv : 0 ≤ V) (hj : 0 ≤ J)
    (test : ∀ m : ℕ, 10 ≤ m →
      1/(1050*(m:ℝ)) < η + √(V*J)/cosh (13*(m:ℝ)/10)) :
    exp (1/(500*η)) < V*J := by
  let x := 1/η
  have hx : 100000 ≤ x := by
    unfold x
    rw [le_div_iff₀ he]
    linarith
  let m := ⌊x/1100⌋₊
  have hm : 10 ≤ m := Nat.le_floor (by norm_num; linarith)
  have hm' : (m:ℝ) ≤ x/1100 := Nat.floor_le (by linarith)
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hmx : x/1100 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hx' : x*η=1 := by unfold x; field_simp
  have hmargin : 22*η/21 ≤ 1/(1050*(m:ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hm' he.le, hx']
  have ht := test m hm
  let b := 13*(m:ℝ)/10
  have hc : η/21 * cosh b < √(V*J) :=
    (lt_div_iff₀ (cosh_pos b)).mp (by dsimp [b]; linarith only [ht,hmargin])
  have ha := mul_lt_mul_of_pos_right (absorb x m hx hmx) he
  rw [show 42*x*exp (x/1000)*η = 42*exp (x/1000) by
        linear_combination 42*exp (x/1000)*hx'] at ha
  have hr : exp (x/1000) < √(V*J) := by
    apply lt_trans _ hc
    rw [cosh_eq]
    dsimp [b]
    linarith only [ha,mul_pos he (exp_pos (-(13*(m:ℝ)/10)))]
  have hz := pow_lt_pow_left₀ hr (exp_pos _).le (by decide : 2 ≠ (0:ℕ))
  rw [Real.sq_sqrt (mul_nonneg hv hj), sq, ← exp_add,
      show x/1000+x/1000=1/(500*η) by unfold x; ring] at hz
  exact hz

end AreaAlgebra.Stencil
