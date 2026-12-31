import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite endpoint responses

The chart taking b to infinity has derivative (x-b)⁻². The identities
below check the logarithmic derivative, pullback, normalization and
composition used in Sections 6 and H. They involve ordinary real maps.
-/

open Real
namespace AreaAlgebra.OrbitAnchor

noncomputable def ratio (a b u v x y : ℝ) : ℝ :=
  (x-y)^2 * a * b / (u-v)^2

/-- Composition of two inverse uniformizing maps with the middle chord
nonzero. -/
theorem compose (a b c d u v x y s t : ℝ) (hne : u ≠ v) :
    ratio (c*a) (d*b) s t x y = ratio a b u v x y * ratio c d s t u v := by
  unfold ratio
  have huv := sub_ne_zero.mpr hne
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  field_simp

theorem mobius (x y a b c d : ℝ) (hx : c*x+d ≠ 0) (hy : c*y+d ≠ 0)
    (hd : a*d-b*c ≠ 0) (hne : x ≠ y) :
    ratio ((a*d-b*c)/(c*x+d)^2) ((a*d-b*c)/(c*y+d)^2)
      ((a*x+b)/(c*x+d)) ((a*y+b)/(c*y+d)) x y = 1 := by
  have id : (a*x+b)/(c*x+d) - (a*y+b)/(c*y+d) =
      (a*d-b*c)*(x-y)/((c*x+d)*(c*y+d)) := by
    rw [div_sub_div _ _ hx hy]
    congr 1
    ring
  have hxy := sub_ne_zero.mpr hne
  unfold ratio
  rw [id]
  have hx' : x*c+d ≠ 0 := by rwa [mul_comm]
  have hy' : y*c+d ≠ 0 := by rwa [mul_comm]
  field_simp

theorem chiral (c L a b : ℝ) (hL : 0 < L) (ha : 0 < a) (hb : 0 < b) :
    -c/12 * log (a*b/L^2) = c/6 * (log L - (log a + log b)/2) := by
  rw [log_div (mul_pos ha hb).ne' (pow_pos hL 2).ne', log_mul ha.ne' hb.ne', log_pow]
  norm_num
  ring

/-- The cocycle for a weight-one field with an anomalous affine term. -/
theorem connection (a b u v : ℝ) (ha : a ≠ 0) (hu : u ≠ 0) :
    (v*a^2 + u*b)/(u*a) = a*(v/u) + b/a := by
  field_simp

/-- Pulling the logarithmic derivative back from the projective chart. -/
theorem anchored {U : ℝ → ℝ} {x b : ℝ} (hd : DifferentiableAt ℝ U x)
    (hdd : DifferentiableAt ℝ (deriv U) x)
    (hx : x ≠ b) (hu : U x ≠ U b)
    (hp : deriv U x ≠ 0) (hq : deriv U b ≠ 0) :
    HasDerivAt (fun z ↦ log (ratio (deriv U z) (deriv U b) (U z) (U b) z b))
      (deriv (deriv U) x / deriv U x - 2*deriv U x/(U x-U b) + 2/(x-b)) x := by
  have hx' := sub_ne_zero.mpr hx
  have hu' := sub_ne_zero.mpr hu
  have h := (((((hasDerivAt_id' x).sub_const b).pow 2).mul hdd.hasDerivAt).mul_const
    (deriv U b)).div ((hd.hasDerivAt.sub_const (U b)).pow 2) (pow_ne_zero 2 hu')
  have hn : (x-b)^2 * deriv U x * deriv U b / (U x-U b)^2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx') hp) hq) (pow_ne_zero _ hu')
  convert h.log hn using 1
  · rfl
  norm_num [Pi.pow_apply]
  field_simp
  ring

/-- A common bounded range cannot contain all means when both endpoint
derivatives can be exponentially small and separation stays fixed. -/
theorem unbounded (c M : ℝ) (hc : 0 < c) :
    ∃ t : ℝ, 0 < t ∧ M < -c/12 * log (t*t) := by
  refine ⟨exp (-6*(M+1)/c), exp_pos _, ?_⟩
  rw [log_mul (exp_pos _).ne' (exp_pos _).ne', log_exp]
  field_simp
  linarith

end AreaAlgebra.OrbitAnchor
