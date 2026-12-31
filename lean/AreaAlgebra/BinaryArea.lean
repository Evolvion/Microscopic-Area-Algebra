import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matched binary vacuum laws

The oscillator projection, the local scalar preparation and the conditional
expectation in the Gaussian state are analytic inputs. The formulas use the
canonical commutator i. Time in the derivative below is the scalar shift
parameter, equal to the squared incident amplitude times the parent cost.
-/

open Real

namespace AreaAlgebra.BinaryArea

/-- The diagonal expectation after shifting the position and momentum means. -/
noncomputable def probability (a d q p : ℝ) : ℝ :=
  exp (-((q-d)^2+p^2)/(2*a))/a

/-- Centering the coherent projector at this distance gives a fair bit. -/
theorem fair (a : ℝ) (ha : 0 < a) (ha' : a < 2) :
    let d := √(2*a*log (2/a))
    0 < d ∧ probability a d 0 0 = 1/2 := by
  have ht := log_pos ((one_lt_div ha).mpr ha')
  have hp := Real.sq_sqrt (by positivity : 0 ≤ 2*a*log (2/a))
  dsimp [probability]
  refine ⟨by positivity, ?_⟩
  rw [zero_sub, neg_sq, hp]
  rw [show -(2*a*log (2/a)+(0:ℝ)^2)/(2*a) = -log (2/a) by field_simp; ring,
    exp_neg, exp_log (by positivity)]
  field_simp

/-- Calibrate both signs with the same displacement. Its momentum component
can have any derivative, even if it is much larger than the position shift. -/
theorem response (a d y v : ℝ) (ha : 0 < a) (hd : 0 < d)
    (hf : probability a d 0 0 = 1/2) :
    HasDerivAt (fun t : ℝ ↦ log 2 *
      (probability a d (t*(2*a*y/(d*log 2))) (t*v) - 1/2)) y 0 := by
  let c := 2*a*y/(d*log 2)
  have he : exp (-(d^2)/(2*a)) / a = 1/2 := by
    simpa [probability] using hf
  have ht : 0 < log 2 := log_pos (by norm_num)
  have hq := (((hasDerivAt_id' (0:ℝ)).mul_const c).sub_const d).pow 2
  have hp := ((hasDerivAt_id' (0:ℝ)).mul_const v).pow 2
  have h := (((((hq.add hp).neg.div_const (2*a)).exp.div_const a).sub_const
     (1/2)).const_mul (log 2))
  refine h.congr_deriv ?_
  simp [c]
  field_simp at he ⊢
  linear_combination y*he

/-- The fair two-sector record cancels its first-order entropy change.
Here x is the deviation in the probability of one. -/
noncomputable def entropy (x : ℝ) : ℝ :=
  (1/2+x)*log (1+2*x) + (1/2-x)*log (1-2*x)

theorem slope (x : ℝ) (hx : |x| < 1/2) :
    HasDerivAt entropy (log (1+2*x)-log (1-2*x)) x := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hx
  have hp : 0 < 1+2*x := by linarith
  have hn : 0 < 1-2*x := by linarith
  have ht := (hasDerivAt_id' x).const_mul 2
  have ha := ((hasDerivAt_id' x).const_add (1/2)).mul
    ((ht.const_add 1).log hp.ne')
  have hb := ((hasDerivAt_id' x).const_sub (1/2)).mul
    ((ht.const_sub 1).log hn.ne')
  refine (ha.add hb).congr_deriv ?_
  field_simp
  ring

/-- A second derivative of four gives a quadratic coefficient of two. -/
theorem hessian : HasDerivAt (deriv entropy) 4 0 := by
  have ht := (hasDerivAt_id' (0:ℝ)).const_mul 2
  have ha := (ht.const_add 1).log (by norm_num)
  have hb := (ht.const_sub 1).log (by norm_num)
  have hh : HasDerivAt (fun x : ℝ ↦ log (1+2*x)-log (1-2*x)) 4 0 :=
    (ha.sub hb).congr_deriv (by norm_num)
  apply hh.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (by norm_num : -(1/2:ℝ)<0) (by norm_num : (0:ℝ)<1/2)]
    with x hx using (slope x (abs_lt.mpr hx)).deriv

/-- Half the oscillation for the central choice, independent of loss. -/
theorem central (η δ : ℝ) (hs : 7/640-δ ≤ η) (hd : δ ≤ 32/10^6) :
    0.0109 < η := by linarith

/-- Single-packet lower bound with exactly two equiprobable area values.
The last signal and cone bounds of Table I are external inputs. -/
theorem binaryLoss (J η q : ℝ) (hj : 0 ≤ J) (he : η ≤ 10/10^6)
    (hq : q ≤ 16/10^9)
    (scan : 104.3/10^6 < η + 32/10^6 + (1+√2)*(log 2/2)*q +
       3/10^11 * √((log 2/2)^2*J)) :
    3.5*10^13 < J := by
  let B := log 2/2
  have hb : 0 < B := by unfold B; linarith [log_two_gt_d9]
  have hb' : B < 0.347 := by unfold B; linarith [log_two_lt_d9]
  have hr : √2 < 1.415 := (sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hc : (1+√2)*B*q ≤ (1+1.415)*0.347*(16/10^9) := by
    refine le_trans (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (1+√2)*B)) ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith) hb'.le hb.le (by norm_num)) (by norm_num)
  have hs : 2076000 < √(B^2*J) := by
    change 104.3/10^6 < η + 32/10^6 + (1+√2)*B*q + 3/10^11 * √(B^2*J) at scan
    linarith only [scan, hc, he]
  have ht := pow_lt_pow_left₀ hs (by norm_num) (by decide : 2 ≠ (0:ℕ))
  rw [sq_sqrt (by positivity)] at ht
  linarith only [ht, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hb'.le 2) hj]

end AreaAlgebra.BinaryArea
