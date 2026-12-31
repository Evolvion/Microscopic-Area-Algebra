import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Point sources for the second variation

Check the interval Hessian from the modular and logarithmic terms,
the change of variables, the primitive and constants of the weight
four calculation. Compute the cubic least-squares distance at infinity
by an explicit integral and complete squares.
-/

open Filter Topology Real

namespace AreaAlgebra.PulseEndpoint
noncomputable section

/-- U is the modular energy change, L is log of the normalized chord.
The formula for relative entropy is the input from the chiral theory. -/
theorem hessian {c P : ℝ} {S U L : ℝ → ℝ}
    (formula : S =ᶠ[𝓝 0] fun α ↦ U α - c/6*L α)
    (smooth : ∀ᶠ α in 𝓝 0, DifferentiableAt ℝ U α ∧ DifferentiableAt ℝ L α)
    (flat : HasDerivAt (deriv U) 0 0)
    (chord : HasDerivAt (deriv L) (-P/4) 0) :
    HasDerivAt (deriv S) (c/24*P) 0 := by
  have he : deriv S =ᶠ[𝓝 0] fun α ↦ deriv U α - c/6*deriv L α := by
    refine formula.deriv.trans ?_
    filter_upwards [smooth] with α h
    exact (h.1.hasDerivAt.fun_sub (h.2.hasDerivAt.const_mul (c/6))).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert flat.fun_sub (chord.const_mul (c/6)) using 1
  ring

def change (v t x : ℝ) := (x-v^2*t)/(1-x*t)
def scale (v t x : ℝ) := (1-v^2*t^2)/(1-x*t)^2
def green (v x y : ℝ) := (x+v)*(v-y)/(2*v)

theorem speed {v t x : ℝ} (hx : 1-x*t ≠ 0) :
    HasDerivAt (change v t) (scale v t x) x := by
  have d := ((hasDerivAt_id' x).sub_const (v^2*t)).fun_div
    (((hasDerivAt_id' x).mul_const t).const_sub 1) hx
  convert d using 1
  · rfl
  unfold scale
  ring

theorem covariant {v t x y : ℝ} (hv : 0 < v) (hx : 1-x*t ≠ 0) (hy : 1-y*t ≠ 0) :
    green v (change v t x) (change v t y) ^ 2 =
      scale v t x * scale v t y * green v x y ^ 2 := by
  have hx' : 1-t*x ≠ 0 := by rwa [mul_comm t]
  have hy' : 1-t*y ≠ 0 := by rwa [mul_comm t]
  unfold green change scale
  field_simp [hx, hy, hx', hy']
  ring

def pole (R a : ℝ) (n : ℕ) (x : ℝ) := a/(R-x)^n

theorem poleStep (R a : ℝ) (n : ℕ) {x : ℝ} (hx : x ≠ R) :
    HasDerivAt (pole R a (n+1)) (pole R (a*(n+1)) (n+2) x) x := by
  have hn := sub_ne_zero.mpr hx.symm
  have d := (hasDerivAt_const x a).fun_div
    (((hasDerivAt_id' x).const_sub R).fun_pow (n+1)) (pow_ne_zero _ hn)
  convert d using 1
  · rfl
  unfold pole
  rw [Nat.add_sub_cancel]
  push_cast
  simp only [pow_add]
  field_simp
  ring

theorem fourth {R x : ℝ} (hr : 0 < R) (hx : x ≠ R) :
    deriv (deriv (deriv (deriv (pole R (R^8/840) 4)))) x = (1/(1-x/R)^4)^2 := by
  have he (a : ℝ) (n : ℕ) : deriv (pole R a (n+1)) =ᶠ[𝓝 x] pole R (a*(n+1)) (n+2) :=
    (eventually_ne_nhds hx).mono fun _ hz ↦ (poleStep R a n hz).deriv
  rw [(he _ 3).deriv.deriv.deriv_eq, (he _ 4).deriv.deriv_eq, (he _ 5).deriv_eq,
    (poleStep _ _ 6 hx).deriv]
  norm_num [pole]
  rw [show (1-x/R) = (R-x)/R by field_simp]
  have hn := sub_ne_zero.mpr hx.symm
  field_simp
  ring

def F (a : ℝ) (n : ℕ) (x : ℝ) := a*x^(n+1)/(n+1)

theorem moment (a : ℝ) (n : ℕ) (x : ℝ) : HasDerivAt (F a n) (a*x^n) x := by
  convert ((((hasDerivAt_id' x).fun_pow (n+1)).const_mul a).div_const (n+1 : ℝ)) using 1
  · rfl
  rw [Nat.add_sub_cancel]
  push_cast
  field_simp


/-- Integrate a general quartic square by its polynomial primitive. -/
theorem quartic (a b c d e : ℝ) :
    (∫ x in (-1:ℝ)..1, (a + b*x + c*x^2 + d*x^3 + e*x^4)^2) =
    2*(a^2 + (b^2+2*a*c)/3 + (c^2+2*a*e+2*b*d)/5 + (d^2+2*c*e)/7 + e^2/9) := by
  let f := fun x ↦ a + b*x + c*x^2 + d*x^3 + e*x^4
  let A := fun x ↦ F (a^2) 0 x + F (2*a*b) 1 x + F (b^2+2*a*c) 2 x +
    F (2*a*d+2*b*c) 3 x + F (c^2+2*a*e+2*b*d) 4 x + F (2*b*e+2*c*d) 5 x +
    F (d^2+2*c*e) 6 x + F (2*d*e) 7 x + F (e^2) 8 x
  have hd (x : ℝ) : HasDerivAt A (f x ^ 2) x := by
    have h := (moment (a^2) 0 x).fun_add (moment (2*a*b) 1 x)
    have h₁ := (h.fun_add (moment (b^2+2*a*c) 2 x)).fun_add (moment (2*a*d+2*b*c) 3 x)
    have h₂ := (h₁.fun_add (moment (c^2+2*a*e+2*b*d) 4 x)).fun_add (moment (2*b*e+2*c*d) 5 x)
    have h₃ := (h₂.fun_add (moment (d^2+2*c*e) 6 x)).fun_add (moment (2*d*e) 7 x)
    convert h₃.fun_add (moment (e^2) 8 x) using 1
    unfold f
    ring
  have hc : Continuous (fun x ↦ f x^2) := by unfold f; fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hd x) (hc.intervalIntegrable (-1) 1)
  refine hi.trans ?_
  norm_num [A,F]
  ring

def error (a b c d : ℝ) :=
  ∫ x in (-1:ℝ)..1, (a + b*x + c*x^2 + d*x^3 + 1/24*x^4)^2

/-- All cubics occur by varying a,b,c,d. The residual at the given
minimizer is (35 x^4 - 30 x^2 + 3)/840. -/
theorem projection :
    error (1/280) 0 (-1/28) 0 = 2/99225 ∧
    ∀ a b c d, 2/99225 ≤ error a b c d := by
  constructor
  · rw [error, quartic]
    norm_num
  intro a b c d
  rw [error, quartic]
  have h : 0 ≤ 2*(a-1/280+(c+1/28)/3)^2 + (8/45)*(c+1/28)^2 +
      (2/3)*(b+3*d/5)^2 + (8/175)*d^2 := by positivity
  linarith only [h]

theorem normalization (c R : ℝ) :
    R * (2*(c/(48*π^2))^2) * (1/140) * π = R*c^2/(161280*π^3) := by
  field_simp
  ring

theorem pointCost {c R I B s : ℝ} (hc : 0 < c) (hR : 0 < R) (hi : 0 < I)
    (hs : 0 < s) (θ : ℝ)
    (hb : 4*B = (R*c^2/(288*π^2))^2*I/(R*c^2/(161280*π^3))) :
    (1-θ)^2*(c/(135*s^4))^2/(4*B) =
      (1-θ)^2/R * (288^2*π/(135^2*161280*s^8*I)) := by
  rw [hb]
  field_simp

theorem distant : 288^2*π/(135^2*161280*(2/99225)) = 7*π/5 := by ring

end
end AreaAlgebra.PulseEndpoint
