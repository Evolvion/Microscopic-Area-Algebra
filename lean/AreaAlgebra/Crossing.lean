import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The crossing contribution to the vacuum commutator

The two radii are positive. At positive time the null endpoints either
interlace or give no contribution. The open cases suffice for continuous
densities. The boundary convention for a derivative at a single endpoint
is never used in the proof. The Fourier reduction and the gravitational
bracket are inputs from the article.
-/

open MeasureTheory Real

namespace AreaAlgebra.Crossing

noncomputable def lapse (u x : ℝ) :=
  if |x| < u then (u^2-x^2)/(2*u) else 0

noncomputable def slope (u x : ℝ) :=
  if |x| < u then -x/u else 0

noncomputable def endpoints (v u t : ℝ) :=
  slope u (t-v) + slope u (t+v) - (lapse u (t+v) - lapse u (t-v))/v

def Interlace (v u t : ℝ) : Prop := |v-u| < t ∧ t < v+u

noncomputable def kernel (v u t : ℝ) :=
  if |v-u| < t ∧ t < v+u then (v^2+u^2-t^2)/(2*v*u) else 0

/-- After sorting, the projected boundary endpoints have one possible
interlacing order for positive time. -/
theorem order (v u t : ℝ) :
    Interlace v u t ↔ -v < t-u ∧ t-u < v ∧ v < t+u := by
  rw [Interlace, abs_lt]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- Both endpoints inside the second interval give exact cancellation. -/
theorem inside {v u t : ℝ} (hv : 0 < v) (hu : 0 < u)
    (hl : |t-v| < u) (hr : |t+v| < u) : endpoints v u t = 0 := by
  simp only [endpoints, slope, lapse, ite_eq_left hl, ite_eq_left hr]
  field_simp
  ring

theorem outside {v u t : ℝ} (hl : u ≤ |t-v|) (hr : u ≤ |t+v|) :
    endpoints v u t = 0 := by
  simp [endpoints, slope, lapse, not_lt.mpr hl, not_lt.mpr hr]

theorem oneInside {v u t : ℝ} (hv : 0 < v) (hu : 0 < u)
    (hl : |t-v| < u) (hr : u ≤ |t+v|) :
    endpoints v u t = (v^2+u^2-t^2)/(2*v*u) := by
  simp only [endpoints, slope, lapse, ite_eq_left hl, ite_eq_right (not_lt.mpr hr)]
  field_simp
  ring

/-- The full piecewise formula, including both nested configurations
and the disjoint case. The excluded equality is a null endpoint contact. -/
theorem exactKernel {v u t : ℝ} (hv : 0 < v) (hu : 0 < u) (ht : 0 < t)
    (h₁ : t ≠ |v-u|) :
    endpoints v u t = kernel v u t := by
  have he : |t+v| = t+v := abs_of_pos (by linarith)
  unfold kernel
  split
  next h =>
    obtain ⟨⟨h₃,h₄⟩,h₅⟩ := (and_congr_left' abs_lt).mp h
    exact oneInside hv hu (abs_lt.mpr ⟨by linarith, by linarith⟩) (by linarith)
  next h =>
    by_cases hr : t+v < u
    · exact inside hv hu (abs_lt.mpr ⟨by linarith, by linarith⟩) (by linarith)
    · apply outside _ (by linarith)
      by_contra! hleft
      obtain ⟨h₃,h₄⟩ := abs_lt.mp hleft
      have h₅ : u < t+v := by
        rcases (not_lt.mp hr).eq_or_lt with q | q
        · exact (h₁ (by rw [abs_of_neg (by linarith : v-u < 0)]; linarith)).elim
        · exact q
      exact h ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, by linarith⟩

/-- The dimensionless cross ratio in the vacuum bracket of one chirality. -/
theorem ratio {v u t : ℝ} (hv : 0 < v) (hu : 0 < u) :
    1-2*((t+u-v)*(t-u+v))/((2*v)*(2*u)) = (v^2+u^2-t^2)/(2*v*u) := by
  field_simp
  ring

theorem normalization {c : ℝ} (hc : 0 < c) :
    (6*π/c) * (c/6)^2 / 2 = (π*c/3)/4 := by
  field_simp
  ring

/-- A product of smooth radial densities is one instance of the measure μ.
No interchange of oscillatory Fourier integrals is needed for this step. -/
theorem radialAverage {μ : Measure (ℝ × ℝ)} {t : ℝ} (ht : 0 < t)
    (hs : ∀ᵐ r ∂μ, 0 < r.1 ∧ 0 < r.2 ∧ t ≠ |r.1-r.2|) :
    (∫ r, endpoints r.1 r.2 t ∂μ) / 2 =
      (∫ r, kernel r.1 r.2 t ∂μ) / 2 := by
  congr 1
  apply integral_congr_ae
  filter_upwards [hs] with r hr
  exact exactKernel hr.1 hr.2.1 ht hr.2.2

/-- On the crossing set the dimensionless factor lies strictly between
minus one and one. -/
theorem kernelRange {v u t : ℝ} (hv : 0 < v) (hu : 0 < u) (h : Interlace v u t) :
    |kernel v u t| < 1 := by
  obtain ⟨h₁,h₂⟩ := h
  rw [kernel, ite_eq_left ⟨h₁,h₂⟩, abs_lt]
  have h₃ := sq_lt_sq.mpr (show |v-u| < |t| by rwa [abs_of_pos ((abs_nonneg _).trans_lt h₁)])
  have h₄ := pow_lt_pow_left₀ h₂ ((abs_nonneg _).trans h₁.le) (by decide : 2 ≠ 0)
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> nlinarith only [h₃, h₄]

end AreaAlgebra.Crossing
