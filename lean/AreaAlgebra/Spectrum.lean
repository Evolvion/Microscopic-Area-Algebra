import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A spacelike test on the translated rim

The proof separates geometry, separation from the double light cone,
and the exponential lower bound. Fourier inversion and spectral calculus
enter through the scalar estimates on the paired test.
-/

namespace AreaAlgebra.Spectrum

/-- Unit-radius response for a ray perpendicular to the scan direction. -/
noncomputable def rim (t s : ℝ) : ℝ := max 0 ((1 - (1+s)^2 - t^2)/2)

/-- A time-reflected pair gives the same scan. -/
theorem reversed (t s : ℝ) : rim (-t) s = rim t s := by
  simp [rim]

theorem hinge (a b : ℝ) (hb : 0 ≤ b) :
    |max 0 (a-b) - max 0 a| ≤ b := by
  rcases le_total a 0 with ha | ha
  · rw [max_eq_left (show a-b ≤ 0 by linarith), max_eq_left ha, sub_self, abs_zero]
    exact hb
  rw [max_eq_right ha]
  rcases le_total (a-b) 0 with h | h
  · rw [max_eq_left h, zero_sub, abs_neg, abs_of_nonneg ha]
    linarith
  rw [max_eq_right h, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg hb]

/-- Pointwise error in the rescaled experiment, on both sides of the rim. -/
theorem tangent (L t s : ℝ) (hL : 0 < L) :
    |L * rim (t/L) (s/L) - max 0 (-s)| ≤ (s^2+t^2)/(2*L) := by
  unfold rim
  rw [mul_max_of_nonneg _ _ hL.le, mul_zero,
      show L * ((1 - (1+s/L)^2 - (t/L)^2)/2) = -s-(s^2+t^2)/(2*L) by
        field_simp
        ring]
  exact hinge _ _ (by positivity)

/-- The two frequency windows lie at squared distance at least 1/8
from both signs of the energy cone, including their boundaries. -/
theorem coneGap (ω k u v : ℝ) (hc : |k| ≤ |ω|)
    (h₁ : |u| ≤ 1/4) (h₂ : 3/4 ≤ |v|) :
    1/8 ≤ (ω-u)^2 + (k-v)^2 := by
  have a : 1/2 ≤ |ω-u| + |k-v| := by
    have hu := abs_add_le (ω-u) u
    have hv := abs_add_le (v-k) k
    rw [sub_add_cancel] at hu
    rw [sub_add_cancel, abs_sub_comm v k] at hv
    linarith
  have e := sq_nonneg (|ω-u|-|k-v|)
  have b : (1/2 : ℝ)^2 ≤ (|ω-u|+|k-v|)^2 := by gcongr
  have z : (1/8 : ℝ) ≤ |ω-u|^2 + |k-v|^2 := by nlinarith
  rwa [sq_abs, sq_abs] at z

theorem gaussianLeak (L ω k u v : ℝ) (hL : 0 ≤ L)
    (hc : |k| ≤ |ω|) (h₁ : |u| ≤ 1/4) (h₂ : 3/4 ≤ |v|) :
    Real.exp (-L*((ω-u)^2+(k-v)^2)/4) ≤ Real.exp (-L/32) := by
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left (coneGap ω k u v hc h₁ h₂) hL]

/-- Gaussian localization costs one more order at the tangent profile. -/
theorem envelope (L t s : ℝ) (hL : 0 < L) :
    |max 0 (-s) / L - Real.exp (-((s^2+t^2)/L)) * rim (t/L) (s/L)| ≤
      ((s^2+t^2) * (1/2 + max 0 (-s))) / L^2 := by
  let q := s^2+t^2
  let w := Real.exp (-(q/L))
  let p := max 0 (-s)
  let r := rim (t/L) (s/L)
  have hq : 0 ≤ q := by unfold q; positivity
  have hw : w ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hr : 0 ≤ r := le_max_left _ _
  have hp : 0 ≤ p := le_max_left _ _
  have hpr : L*r ≤ p := by
    unfold r rim p
    rw [mul_max_of_nonneg _ _ hL.le, mul_zero,
        show L * ((1 - (1+s/L)^2 - (t/L)^2)/2) = -s-q/(2*L) by
          unfold q; field_simp; ring]
    exact max_le_max le_rfl (sub_le_self _ (by positivity))
  have hpos : w*r ≤ p/L := by
    apply (mul_le_of_le_one_left hr hw).trans
    rwa [le_div_iff₀ hL, mul_comm]
  change |p/L-w*r| ≤ q*(1/2+p)/L^2
  rw [abs_of_nonneg (sub_nonneg.mpr hpos)]
  have he : 1-w ≤ q/L := by
    unfold w
    linarith [Real.add_one_le_exp (-(q/L))]
  have h : p-L*r ≤ q/(2*L) := by
    rw [← neg_sub]
    exact neg_le.mpr (abs_le.mp (tangent L t s hL)).1
  have hh := mul_le_mul he hpr (by positivity : 0 ≤ L*r) (by positivity)
  field_simp at h hh ⊢
  linarith only [h, hh]

open MeasureTheory

/-- Integrate the Gaussian bound over the frequency windows. The measure
absorbs the absolute Fourier density. Both atomic and diffuse spectra work. -/
theorem coneIntegral {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (ω k L : ℝ) (u v : X → ℝ) (hL : 0 ≤ L) (hc : |k| ≤ |ω|)
    (h₁ : ∀ x, |u x| ≤ 1/4) (h₂ : ∀ x, 3/4 ≤ |v x|) :
    |∫ x, Real.exp (-L*((ω-u x)^2+(k-v x)^2)/4) ∂μ| ≤
      Real.exp (-L/32) * μ.real Set.univ := by
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  exact Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact gaussianLeak L ω k _ _ hL hc (h₁ x) (h₂ x)

/-- A signed test need not be positive. Its pointwise errors integrate
against the absolute density on any measure space. -/
theorem integrateError {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (p f g m : X → ℝ)
    (hf : Integrable (fun x ↦ p x * f x) μ)
    (hg : Integrable (fun x ↦ p x * g x) μ)
    (hm : Integrable (fun x ↦ |p x| * m x) μ)
    (he : ∀ x, |f x - g x| ≤ m x) :
    |(∫ x, p x * f x ∂μ) - (∫ x, p x * g x ∂μ)| ≤ ∫ x, |p x| * m x ∂μ := by
  rw [← integral_sub hf hg, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hm
  exact Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (he x) (abs_nonneg _)

/-- The absolute signal is bounded from below by the hinge moment minus
an explicit second-order error. Coordinates may be any measurable model
for the test plane. Integrability is checked analytically for Schwartz tests. -/
theorem signalBound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (p t s : X → ℝ) (L : ℝ) (hL : 0 < L)
    (hf : Integrable (fun x ↦ p x * max 0 (-s x)) μ)
    (hg : Integrable (fun x ↦ p x * (Real.exp (-(((s x)^2+(t x)^2)/L)) *
      rim (t x/L) (s x/L))) μ)
    (hm : Integrable (fun x ↦ |p x| * (((s x)^2+(t x)^2) * (1/2 + max 0 (-s x)))) μ) :
    |∫ x, p x * max 0 (-s x) ∂μ| / L -
      (∫ x, |p x| * (((s x)^2+(t x)^2) * (1/2 + max 0 (-s x))) ∂μ) / L^2 ≤
      |∫ x, p x * (Real.exp (-(((s x)^2+(t x)^2)/L)) * rim (t x/L) (s x/L)) ∂μ| := by
  have he := integrateError (μ := μ) p
    (fun x ↦ max 0 (-s x)/L)
    (fun x ↦ Real.exp (-(((s x)^2+(t x)^2)/L)) * rim (t x/L) (s x/L))
    (fun x ↦ (((s x)^2+(t x)^2) * (1/2 + max 0 (-s x))) / L^2)
    (by simpa only [← mul_div_assoc] using hf.div_const L) hg
    (by simpa only [← mul_div_assoc] using hm.div_const (L^2))
    (fun x ↦ envelope L (t x) (s x) hL)
  simp_rw [← mul_div_assoc, integral_div] at he
  conv_lhs => lhs; rw [← abs_of_pos hL, ← abs_div]
  linarith only [he, abs_sub_abs_le_abs_sub
    ((∫ x, p x * max 0 (-s x) ∂μ)/L)
    (∫ x, p x * (Real.exp (-(((s x)^2+(t x)^2)/L)) * rim (t x/L) (s x/L)) ∂μ)]

/-- A local approximation error suffices. Outside the scan the Gaussian
pays for the global bound, even if the model has very large norm. -/
theorem windowError (x y η M q g L : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ M)
    (he : 0 ≤ η) (hq : 0 ≤ q) (hl : 0 < L)
    (localTest : q ≤ g*L^2 → |x-y| ≤ η) :
    |Real.exp (-(q/L)) * x - Real.exp (-(q/L)) * y| ≤
      η + (1+M)*Real.exp (-(g*L)) := by
  rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  have hp := (abs_nonneg y).trans hy
  by_cases h : q ≤ g*L^2
  · have hb : Real.exp (-(q/L)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans
      ((localTest h).trans (le_add_of_nonneg_right (by positivity)))
  · have hb : Real.exp (-(q/L)) ≤ Real.exp (-(g*L)) := by
      rw [Real.exp_le_exp, neg_le_neg_iff, le_div_iff₀ hl]
      linarith
    have hu := (abs_sub _ _).trans (add_le_add hx hy)
    exact (mul_le_mul hu hb (Real.exp_pos _).le (by positivity)).trans
      (le_add_of_nonneg_left he)

/-- Assemble the four error terms without assuming a sign for either
pairing. The two leakage estimates are the cone and the omitted tail. -/
theorem combine (signal model L a b D η C M g : ℝ)
    (hs : a/L - b/L^2 ≤ |signal|)
    (ht : |signal-model| ≤ D*η + C*Real.exp (-(g*L)))
    (hm : |model| ≤ C*M*Real.exp (-(g*L))) :
    a/L ≤ b/L^2 + D*η + C*(1+M)*Real.exp (-(g*L)) := by
  have h := abs_add_le (signal-model) model
  rw [sub_add_cancel] at h
  linarith

/-- Explicit large-scale threshold. This step absorbs both the polynomial
prefactor and the term independent of the resource M. -/
theorem scale (a b D η C M g L : ℝ)
    (ha : 0 < a) (hg : 0 < g) (hc : 0 < C) (hL : 0 < L)
    (h₁ : 4*b ≤ a*L) (h₂ : 4*D*η*L ≤ a) (h₃ : 64*C ≤ a*g^2*L)
    (test : a/L ≤ b/L^2 + D*η + C*(1+M)*Real.exp (-(g*L))) :
    Real.exp (g*L/2) ≤ M := by
  have htest : a ≤ 2*L*C*(1+M)*Real.exp (-(g*L)) := by
    field_simp at test
    rw [mul_comm L g] at test
    apply le_of_mul_le_mul_right _ hL
    linarith only [test, h₁, mul_le_mul_of_nonneg_right h₂ hL.le]
  have hmain := mul_le_mul_of_nonneg_right htest (Real.exp_pos (g*L)).le
  rw [mul_assoc (2*L*C*(1+M)), ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      mul_one] at hmain
  have hq : (g*L/4)^2 ≤ (Real.exp (g*L/4))^2 := by
    have h : g*L/4 ≤ Real.exp (g*L/4) := by linarith [Real.add_one_le_exp (g*L/4)]
    gcongr
  rw [sq (Real.exp _), ← Real.exp_add, show g*L/4+g*L/4 = g*L/2 by ring] at hq
  have hfactor : 4*L*C ≤ a * Real.exp (g*L/2) := by
    linarith only [mul_le_mul_of_nonneg_left hq ha.le,
      mul_le_mul_of_nonneg_right h₃ hL.le]
  have hf := mul_le_mul_of_nonneg_right hfactor (Real.exp_pos (g*L/2)).le
  rw [mul_assoc a, ← Real.exp_add, add_halves] at hf
  have hlarge : 2*Real.exp (g*L/2) ≤ 1+M := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*L*C by positivity)
    linarith only [hf, hmain]
  have hone : 1 ≤ Real.exp (g*L/2) := Real.one_le_exp_iff.mpr (by positivity)
  linarith

/-- The measured precision fixes L. The two explicit threshold conditions
are automatic for sufficiently small positive precision. -/
theorem exponential (a b D η C V J g : ℝ)
    (ha : 0 < a) (hg : 0 < g) (hc : 0 < C) (hd : 0 < D) (he : 0 < η)
    (hv : 0 ≤ V) (hj : 0 ≤ J)
    (h₁ : 4*b ≤ a*(a/(4*D*η))) (h₃ : 64*C ≤ a*g^2*(a/(4*D*η)))
    (test : ∀ L : ℝ, 0 < L →
      a/L ≤ b/L^2 + D*η + C*(1+Real.sqrt (V*J))*Real.exp (-(g*L))) :
    Real.exp ((g*a/(4*D))/η) ≤ V*J := by
  let L := a/(4*D*η)
  have hl : 0 < L := by unfold L; positivity
  have h₂ : 4*D*η*L ≤ a := by unfold L; exact (mul_div_cancel₀ _ (by positivity)).le
  have h := scale _ _ _ _ _ _ _ _ ha hg hc hl h₁ h₂ h₃ (test L hl)
  have hsq := pow_le_pow_left₀ (Real.exp_pos _).le h 2
  rw [Real.sq_sqrt (mul_nonneg hv hj), sq, ← Real.exp_add, add_halves] at hsq
  rwa [show g*L = g*a/(4*D)/η by unfold L; ring] at hsq

/-- No finite resource satisfies the exact test at every scale. -/
theorem exactImpossible (a b C M g : ℝ) (ha : 0 < a) (hg : 0 < g) (hc : 0 < C)
    (test : ∀ L : ℝ, 0 < L →
      a/L ≤ b/L^2 + C*(1+M)*Real.exp (-(g*L))) : False := by
  let L := max (max (4*b/a) (64*C/(a*g^2))) (max 1 (2*M/g))
  have h₁ : 4*b ≤ a*L := by
    rw [mul_comm a L, ← div_le_iff₀ ha]
    exact le_max_of_le_left (le_max_left _ _)
  have h₃ : 64*C ≤ a*g^2*L := by
    rw [mul_comm (a*g^2) L, ← div_le_iff₀ (by positivity : 0 < a*g^2)]
    exact le_max_of_le_left (le_max_right _ _)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_of_le_right (le_max_left _ _))
  have hM : 2*M ≤ L*g := (div_le_iff₀ hg).mp (le_max_of_le_right (le_max_right _ _))
  have h := scale a b 0 0 C M g L ha hg hc hL h₁ (by simpa using ha.le) h₃
    (by simpa using test L hL)
  linarith [Real.add_one_le_exp (g*L/2)]

end AreaAlgebra.Spectrum
