import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering an endpoint density from classical brackets

The gravitational Poisson bracket is an input. These lemmas use the two
shifted null endpoints. The maps of the other null coordinate give zero
for nested intervals. All bracket data below are in units of πc/3.
-/

open MeasureTheory Real

namespace AreaAlgebra.BracketRecovery

def leftRadius (r h x : ℝ) := r+h*(1+x)
def rightRadius (r h y : ℝ) := r+h*(-1+y)
def offset (x y : ℝ) := 2+x-y

theorem nested {r h x y : ℝ} (hh : 0 < h) (hr : 6*h < r)
    (hx : |x| < 2) (hy : |y| < 2) :
    h < (r+3*h)-(r+h) ∧ r+3*h-4*h < leftRadius r h x ∧
    leftRadius r h x < r+3*h ∧ r+h-4*h < rightRadius r h y ∧
    rightRadius r h y < r+h ∧ h < leftRadius r h x + rightRadius r h y := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hx
  obtain ⟨hl',hu'⟩ := abs_lt.mp hy
  unfold leftRadius rightRadius
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [hh, hr, mul_lt_mul_of_pos_left hl hh, mul_lt_mul_of_pos_left hu hh,
      mul_lt_mul_of_pos_left hl' hh, mul_lt_mul_of_pos_left hu' hh]

theorem crossing {h : ℝ} (hh : 0 < h) (r x y : ℝ) :
    |leftRadius r h x - rightRadius r h y| < h ↔ |offset x y| < 1 := by
  have he : leftRadius r h x - rightRadius r h y = h * offset x y := by
    unfold leftRadius rightRadius offset
    ring
  rw [he, abs_mul, abs_of_pos hh]
  exact ⟨fun a ↦ lt_of_mul_lt_mul_left (by simpa using a : h * |offset x y| < h * 1) hh.le,
    fun a ↦ mul_lt_of_lt_one_right hh a⟩

/-- Only the short differences in the numerator are divided differences. -/
noncomputable def Z (U : ℝ → ℝ) (D : ℝ → ℝ → ℝ) (r h x y : ℝ) : ℝ :=
  let v := leftRadius r h x
  let u := rightRadius r h y
  let a := -h/2-v
  let b := -h/2+v
  let a' := h/2-u
  let b' := h/2+u
  D b b' * D a a' / ((U b-U a) * (U b'-U a'))

theorem factor {r h x y : ℝ} {D : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hd : ∀ a b, U b - U a = (b-a)*D a b)
    :
    let v := leftRadius r h x
    let u := rightRadius r h y
    let a := -h/2-v
    let b := -h/2+v
    let a' := h/2-u
    let b' := h/2+u
    ((U b'-U b)*(U a'-U a))/((U b-U a)*(U b'-U a')) =
      h^2*(1-offset x y ^ 2)*Z U D r h x y := by
  dsimp only [Z]
  rw [hd (-h/2+leftRadius r h x) (h/2+rightRadius r h y),
    hd (-h/2-leftRadius r h x) (h/2-rightRadius r h y)]
  rw [show h/2+rightRadius r h y-(-h/2+leftRadius r h x) =
        h*(1-offset x y) by unfold leftRadius rightRadius offset; ring,
      show h/2-rightRadius r h y-(-h/2-leftRadius r h x) =
        h*(1+offset x y) by unfold leftRadius rightRadius offset; ring]
  ring

theorem reflect {U : ℝ → ℝ} {D : ℝ → ℝ → ℝ} (hs : ∀ x y, D x y = D y x) (r h x y : ℝ) :
    offset (-y) (-x) = offset x y ∧ Z U D r (-h) (-y) (-x) = Z U D r h x y := by
  constructor
  · unfold offset
    ring
  have hl : leftRadius r (-h) (-y) = rightRadius r h y := by
    unfold leftRadius rightRadius
    ring
  have hr : rightRadius r (-h) (-x) = leftRadius r h x := by
    unfold leftRadius rightRadius
    ring
  dsimp only [Z]
  rw [hl, hr, neg_neg, hs (h/2+rightRadius r h y), hs (h/2-rightRadius r h y)
    (-h/2-leftRadius r h x)]
  ring

theorem atZero {D : ℝ → ℝ → ℝ} {U U' : ℝ → ℝ}
    (hu : ∀ a, D a a = U' a) (r x y : ℝ) :
    Z U D r 0 x y = U' r * U' (-r) / (U r-U (-r))^2 := by
  simp only [Z, leftRadius, rightRadius, zero_mul, add_zero, neg_zero, zero_div,
    zero_add, zero_sub, hu]
  ring

noncomputable def estimate (P J h B : ℝ) := (P-4*B)/(2*J*h^2)

/-- Removing the constant part of the bracket gives the weighted
average, with no Taylor approximation. μ is restricted to the crossing set. -/
theorem exactAverage {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {w z : Ω → ℝ} {J h P B : ℝ}
    (hi : Integrable (fun x ↦ w x * z x) μ) (hj : 0 < J) (hh : 0 < h)
    (hp : (∫ _ : Ω, (1:ℝ) ∂μ) = P)
    (hb : B = (∫ x, 1 - (2*h^2)*(w x*z x) ∂μ)/4) :
    estimate P J h B = (∫ x, w x*z x ∂μ)/J := by
  rw [estimate, hb, integral_sub (integrable_const _) (hi.const_mul _), hp, integral_const_mul]
  field_simp
  ring

/-- Opposite shifts cancel the linear terms in the two Taylor bounds. -/
theorem symmetricError {zp zm z d h M : ℝ}
    (hp : |zp - z - h*d| ≤ M*h^2/2)
    (hm : |zm - z + h*d| ≤ M*h^2/2) :
    |zp+zm-2*z| ≤ M*h^2 := by
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hp).1, (abs_le.mp hp).2,
    (abs_le.mp hm).1, (abs_le.mp hm).2]

theorem averageError {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {w zp zm : Ω → ℝ} {J D M h : ℝ}
    (hw : Integrable w μ)
    (hp : Integrable (fun x ↦ w x*zp x) μ) (hm : Integrable (fun x ↦ w x*zm x) μ)
    (hj : (∫ x, w x ∂μ) = J) (hj' : 0 < J)
    (hs : (∫ x, w x*zm x ∂μ) = ∫ x, w x*zp x ∂μ)
    (he : ∀ᵐ x ∂μ, 0 ≤ w x ∧ |zp x+zm x-2*D| ≤ M*h^2) :
    |(∫ x, w x*zp x ∂μ)/J - D| ≤ M*h^2/2 := by
  have hh : ∀ᵐ x ∂μ, (2*D-M*h^2)*w x ≤ w x*zp x + w x*zm x ∧
                   w x*zp x + w x*zm x ≤ (2*D+M*h^2)*w x := by
    filter_upwards [he] with x hx
    obtain ⟨hl,hu⟩ := abs_le.mp hx.2
    constructor <;> linarith only [mul_le_mul_of_nonneg_left hl hx.1,
      mul_le_mul_of_nonneg_left hu hx.1]
  have hl := integral_mono_ae (hw.const_mul (2*D-M*h^2)) (hp.add hm)
    (hh.mono fun _ ha ↦ ha.1)
  have hu := integral_mono_ae (hp.add hm) (hw.const_mul (2*D+M*h^2))
    (hh.mono fun _ ha ↦ ha.2)
  simp only [Pi.add_apply, integral_const_mul, integral_add hp hm, hs, hj] at hl hu
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hj', div_le_iff₀ hj']
  constructor <;> linarith only [hl, hu]

/-- Bracket noise enters in the same units as B/κ in the article. -/
theorem sensitivity {P J h B B' ε : ℝ} (hj : 0 < J) (hh : 0 < h)
    (he : |B'-B| ≤ ε) :
    |estimate P J h B' - estimate P J h B| ≤ 2*ε/(J*h^2) := by
  have heq : estimate P J h B' - estimate P J h B = -(2*(B'-B)/(J*h^2)) := by
    unfold estimate
    field_simp
    ring
  rw [heq, abs_neg, abs_div, abs_of_pos (show 0 < J*h^2 by positivity),
    abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right (by gcongr) (by positivity)

theorem fourthRootScale {P J h B B' D M : ℝ} (hj : 0 < J) (hh : 0 < h)
    (he : |B'-B| ≤ h^4)
    (hb : |estimate P J h B - D| ≤ M*h^2/2) :
    |estimate P J h B' - D| ≤ (M/2+2/J)*h^2 := by
  refine (abs_sub_le _ (estimate P J h B) _).trans ?_
  apply (add_le_add (sensitivity hj hh he) hb).trans_eq
  field_simp
  ring

/-- Pass from density error to log length, with an explicit constant
on the positive part of the domain. -/
theorem logBound {d D r E : ℝ} (hr : 0 < r) (hd : r ≤ d) (hD : r ≤ D)
    (h : |d-D| ≤ E) : |log d - log D| ≤ E/r := by
  have h₁ := hr.trans_le hd
  have h₂ := hr.trans_le hD
  have he := (abs_nonneg _).trans h
  have ha := Real.log_le_sub_one_of_pos (div_pos h₁ h₂)
  have hb := Real.log_le_sub_one_of_pos (div_pos h₂ h₁)
  rw [Real.log_div h₁.ne' h₂.ne', div_sub_one h₂.ne'] at ha
  rw [Real.log_div h₂.ne' h₁.ne', div_sub_one h₁.ne'] at hb
  obtain ⟨hl,hu⟩ := abs_le.mp h
  rw [abs_le]
  constructor
  · have hc := (div_le_div_of_nonneg_right
      (show D-d ≤ E by linarith only [hl]) h₁.le).trans (div_le_div_of_nonneg_left he hr hd)
    linarith only [hb,hc]
  · have hc := (div_le_div_of_nonneg_right hu h₂.le).trans (div_le_div_of_nonneg_left he hr hD)
    linarith only [ha,hc]

end AreaAlgebra.BracketRecovery
