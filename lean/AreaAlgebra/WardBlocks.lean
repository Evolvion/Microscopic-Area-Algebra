import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extracting the two-stress norm from the Ward identity

On the real cross-ratio axis away from the pole, differentiate H with
the global conformal Casimir. The two identities compare the connected
and disconnected terms of the four-point function. The Ward identity
and the interpretation of a block coefficient are representation inputs.
-/

open Filter Topology

namespace AreaAlgebra.WardBlocks
noncomputable section

def t (z : ℝ) : ℝ := z / (1-z)
def H (z : ℝ) : ℝ := t z - z
def B (z : ℝ) : ℝ := t z^2 + z^2
def C (z : ℝ) : ℝ := 4 * (t z^3 - z^3)
def shift (a : ℝ) (f : ℝ → ℝ) (z : ℝ) :=
  z^2 * ((1-z) * deriv (deriv f) z - deriv f z) - a*f z

theorem primitive {z : ℝ} (hz : z ≠ 1) : H z = z^2/(1-z) := by
  have hn := sub_ne_zero.mpr hz.symm
  unfold H t
  field_simp
  ring

theorem tDeriv {z : ℝ} (hz : z ≠ 1) : HasDerivAt t ((1+t z)^2) z := by
  have hn := sub_ne_zero.mpr hz.symm
  have h := (hasDerivAt_id' z).div ((hasDerivAt_id' z).const_sub 1) hn
  convert h using 1
  · rfl
  unfold t
  field_simp
  ring

theorem hDeriv {z : ℝ} (hz : z ≠ 1) :
    HasDerivAt H ((1+t z)^2-1) z :=
  (tDeriv hz).fun_sub (hasDerivAt_id' z)

theorem bDeriv {z : ℝ} (hz : z ≠ 1) :
    HasDerivAt B (2*t z*(1+t z)^2 + 2*z) z := by
  convert ((tDeriv hz).fun_pow 2).fun_add ((hasDerivAt_id' z).fun_pow 2) using 1
  · rfl
  norm_num

theorem cDeriv {z : ℝ} (hz : z ≠ 1) :
    HasDerivAt C (4*(3*t z^2*(1+t z)^2 - 3*z^2)) z := by
  convert (((tDeriv hz).fun_pow 3).fun_sub ((hasDerivAt_id' z).fun_pow 3)).const_mul 4 using 1
  · rfl
  norm_num

theorem firstStep {z : ℝ} (hz : z ≠ 1) : shift 0 H z = B z := by
  have hh : deriv H =ᶠ[𝓝 z] fun x ↦ (1+t x)^2-1 :=
    (eventually_ne_nhds hz).mono fun _ hx ↦ (hDeriv hx).deriv
  have d := ((((tDeriv hz).const_add 1).fun_pow 2).sub_const 1).deriv
  rw [shift, hh.deriv_eq, d, (hDeriv hz).deriv, B]
  have hn := sub_ne_zero.mpr hz.symm
  norm_num [t]
  field_simp
  ring

theorem secondStep {z : ℝ} (hz : z ≠ 1) : shift 2 B z = C z := by
  have hh : deriv B =ᶠ[𝓝 z] fun x ↦ 2*t x*(1+t x)^2 + 2*x :=
    (eventually_ne_nhds hz).mono fun _ hx ↦ (bDeriv hx).deriv
  have d := ((((tDeriv hz).const_mul 2).fun_mul
    (((tDeriv hz).const_add 1).fun_pow 2)).fun_add ((hasDerivAt_id' z).const_mul 2)).deriv
  rw [shift, hh.deriv_eq, d, (bDeriv hz).deriv, B, C]
  have hn := sub_ne_zero.mpr hz.symm
  norm_num [t]
  field_simp
  ring

theorem thirdStep {z : ℝ} (hz : z ≠ 1) :
    shift 6 C z = 36*(z^4 + t z^4) := by
  have hh : deriv C =ᶠ[𝓝 z] fun x ↦ 4*(3*t x^2*(1+t x)^2 - 3*x^2) :=
    (eventually_ne_nhds hz).mono fun _ hx ↦ (cDeriv hx).deriv
  have d := ((((((tDeriv hz).fun_pow 2).const_mul 3).fun_mul
    (((tDeriv hz).const_add 1).fun_pow 2)).fun_sub
      (((hasDerivAt_id' z).fun_pow 2).const_mul 3)).const_mul 4).deriv
  rw [shift, hh.deriv_eq, d, (cDeriv hz).deriv, C]
  have hn := sub_ne_zero.mpr hz.symm
  norm_num [t]
  field_simp
  ring


theorem connected {z : ℝ} (hz : z ≠ 1) :
    shift 1 H z = z^2*(1-z+z^2)/(1-z)^2 := by
  calc
    _ = shift 0 H z - H z := by unfold shift; ring
    _ = _ := by
      rw [firstStep hz, primitive hz, B, t]
      have hn := sub_ne_zero.mpr hz.symm
      field_simp
      ring

theorem shiftCongr {z : ℝ} {f g : ℝ → ℝ} (a : ℝ) (h : f =ᶠ[𝓝 z] g) :
    shift a f z = shift a g z := by
  rw [shift, shift, h.deriv.deriv_eq, h.deriv_eq, h.eq_of_nhds]

theorem disconnected {z : ℝ} (hz : z ≠ 1) :
    shift 6 (shift 2 (shift 0 H)) z = 36*(z^4 + (z/(1-z))^4) := by
  refine (shiftCongr 6 ?_).trans (thirdStep hz)
  filter_upwards [eventually_ne_nhds hz] with x hx
  refine (shiftCongr 2 ?_).trans (secondStep hx)
  exact (eventually_ne_nhds hx).mono fun _ ht ↦ firstStep ht

/-- At level j+1 the hypergeometric coefficient ratio gives
exactly the cancellation required by the eigenvalue equation. -/
theorem blockCoefficient (h j u v : ℝ)
    (recurrence : (j+1)*(2*h+j)*v = (h+j)^2*u) :
    (h+j+1)*(h+j)*v - (h+j)^2*u = h*(h-1)*v := by
  rw [← recurrence]
  ring

end
end AreaAlgebra.WardBlocks
