import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Width and tolerance for the same exterior tests

The target bounds are pointwise before positive integration. The
fixed-width optimum and availability of a readout with distinct radial
profiles in the two orthogonal sectors are Hilbert space inputs.
-/

open Filter Topology Set Real

namespace AreaAlgebra.PulseLimits

theorem exteriorKernel {x y v : ℝ} (hx : x ≤ 1) (hy : 2 ≤ y)
    (hv : 0 < v) (hv' : v ≤ 1) :
    v^4*(1/(y-x)^4) ≤ 1/(y-v*x)^4 := by
  have ht : 0 < y-v*x := by nlinarith
  have hs : 0 < y-x := by linarith
  have hj : v*(y-v*x) ≤ y-x := by
    have hu : 0 ≤ (1-v)*(y-(1+v)*x) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  have hk := pow_le_pow_left₀ (mul_nonneg hv.le ht.le) hj 4
  rw [mul_pow] at hk
  field_simp
  exact hk

theorem kernelOrder {x y v : ℝ} (hx : -v ≤ x) (hxy : x ≤ y) (hy : y ≤ v)
    (hv : 0 < v) (hv' : v ≤ 1) :
    ((x+v)*(v-y)/(2*v))^2 ≤ ((x+1)*(1-y)/2)^2 := by
  apply pow_le_pow_left₀
  · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  have he : |x*y| ≤ v^2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (abs_le.mpr ⟨hx,hxy.trans hy⟩)
      (abs_le.mpr ⟨hx.trans hxy,hy⟩) (abs_nonneg _) hv.le
  have hp : 0 ≤ (1-v)*(v+x*y) :=
    mul_nonneg (by linarith) (by nlinarith [(abs_le.mp he).1])
  field_simp
  linarith

theorem rescale {v f g a b K : ℝ} (hv : 0 < v)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (ha : v^4*f ≤ a) (hb : v^4*g ≤ b) :
    v^12*(K^2*f*g) ≤ v^2*((v*K)^2*a*b) := by
  have h := mul_le_mul ha hb (by positivity) (le_trans (by positivity) ha)
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ v^4*K^2 by positivity)]

theorem width {v e : ℝ} (hv : 1-e/24 ≤ v) (he : e < 1) : 1-e/2 ≤ v^12 := by
  have h := one_add_mul_le_pow (show -2 ≤ v-1 by linarith) 12
  rw [show 1+(v-1) = v by ring] at h
  norm_num at h
  linarith

theorem slack {a b s e : ℝ} (he : 0 < e) (he' : e < 1) (hs : 0 < s)
    (ha : (1-e/2)*s ≤ a) (hu : a ≤ s) (hb : (1-e/2)*s ≤ b) (hv : b ≤ s) :
    |b-a|/a ≤ e/(2-e) ∧ e/(2-e) < e := by
  have hap : 0 < a := lt_of_lt_of_le (mul_pos (by linarith) hs) ha
  have hd : 0 < 2-e := by linarith
  have hh : |b-a| ≤ e/2*s := abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨(div_le_div_iff₀ hap hd).mpr ?_, (div_lt_iff₀ hd).mpr (by nlinarith)⟩
  linarith only [mul_le_mul_of_nonneg_right hh hd.le, mul_le_mul_of_nonneg_left ha he.le]

noncomputable def linear (c e : ℝ) := π/3*c*(1-e)^2

/-- Squeeze the normalized optimum at fixed positive tolerance
using the broader second profile of width e/24. -/
theorem fixedError {c σ e : ℝ} {M : ℝ → ℝ → ℝ}
    (he : 0 < e)
    (lower : ∀ d, 0 < d → d ≤ e/24 → linear c e ≤ M d e)
    (upper : ∀ d, 0 < d → d ≤ e/24 →
      M d e ≤ linear c e + π/3*σ*(d/(e/24))) :
    Tendsto (fun d ↦ M d e) (𝓝[>] 0) (𝓝 (linear c e)) := by
  have hn : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d ≤ e/24 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < e/24 by positivity))] with d hd hu
    exact ⟨hd,hu.le⟩
  have ht : Tendsto (fun d ↦ linear c e + π/3*σ*(d/(e/24)))
      (𝓝[>] 0) (𝓝 (linear c e)) := by
    have h : Continuous (fun d ↦ linear c e + π/3*σ*(d/(e/24))) := by fun_prop
    simpa [ContinuousWithinAt] using h.continuousWithinAt (x := 0) (s := Ioi 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (hn.mono fun d hd ↦ lower d hd.1 hd.2) (hn.mono fun d hd ↦ upper d hd.1 hd.2)


/-- The order-of-limits gap follows for any positive channel coefficient.
The limits inside this statement are functions supplied by their values
on the respective punctured right neighborhoods. -/
theorem orderGap {c σ : ℝ} {M : ℝ → ℝ → ℝ} (hs : 0 < σ)
    (accuracy : ∀ d, 0 < d → d < 1 → Tendsto (M d) (𝓝[>] 0) (𝓝 (π/3*(c+σ))))
    (lower : ∀ e, 0 < e → e < 1 → ∀ d, 0 < d → d ≤ e/24 → linear c e ≤ M d e)
    (upper : ∀ e, 0 < e → e < 1 → ∀ d, 0 < d → d ≤ e/24 →
      M d e ≤ linear c e + π/3*σ*(d/(e/24))) :
    (∀ᶠ d in 𝓝[>] (0:ℝ), Tendsto (M d) (𝓝[>] 0) (𝓝 (π/3*(c+σ)))) ∧
    (∀ᶠ e in 𝓝[>] (0:ℝ), Tendsto (fun d ↦ M d e) (𝓝[>] 0) (𝓝 (linear c e))) ∧
    Tendsto (linear c) (𝓝[>] 0) (𝓝 (π/3*c)) ∧ π/3*c < π/3*(c+σ) := by
  have hn : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x ∧ x < 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hx hu
    exact ⟨hx,hu⟩
  have hc : Continuous (linear c) := by unfold linear; fun_prop
  refine ⟨hn.mono fun d hd ↦ accuracy d hd.1 hd.2, hn.mono fun e he ↦ ?_, ?_, ?_⟩
  · exact fixedError he.1 (lower e he.1 he.2) (upper e he.1 he.2)
  · simpa [ContinuousWithinAt, linear] using hc.continuousWithinAt (x := 0) (s := Ioi 0)
  · exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hs) (by positivity)

end AreaAlgebra.PulseLimits
