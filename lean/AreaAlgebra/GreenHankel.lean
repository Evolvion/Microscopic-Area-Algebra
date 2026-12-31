import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Squared interval kernel and energy normalization

Check the interval vector field, the change to radial and angular
derivatives, the radial equation and the endpoint scaling. The analytic
Fourier transform, Jacobi completeness and Hankel isometry are separate
inputs established or invoked in the paper.
-/

open Real Filter Topology

namespace AreaAlgebra.GreenHankel
noncomputable section

/-- Left triangle of the squared kernel at radius one. -/
def K (x y : ℝ) := (1+x)^2 * (1-y)^2 / 4

theorem invariant (x y : ℝ) :
    (1-x^2)*deriv (fun u ↦ K u y) x + (1-y^2)*deriv (K x) y +
      2*(x+y)*K x y = 0 := by
  have hx : HasDerivAt (fun u ↦ K u y) _ x :=
    ((((hasDerivAt_id' x).const_add 1).fun_pow 2).mul_const ((1-y)^2)).div_const 4
  have hy : HasDerivAt (K x) _ y :=
    ((((hasDerivAt_id' y).const_sub 1).fun_pow 2).const_mul ((1+x)^2)).div_const 4
  rw [hx.deriv, hy.deriv, K]
  norm_num
  ring

theorem corner {t : ℝ} (ht : 0 < t) (X Y : ℝ) :
    t^2*K (-1+X/t) (-1+Y/t) = X^2*(1-Y/(2*t))^2 := by
  unfold K
  field_simp
  ring

/-- The two jets use the derivatives of a=p/(p+q) at s=p+q. -/
def first (u v r : ℝ) := u + r*v
def second (u v w d r r' : ℝ) := u + 2*r*v + r^2*w + r'*d

theorem angularSplit {s : ℝ} (hs : 0 < s) (a ds da dss dsa daa : ℝ) :
    a*s*second dss dsa daa da ((1-a)/s) (-2*(1-a)/s^2) +
      (1-a)*s*second dss dsa daa da (-a/s) (2*a/s^2) +
      4*(first ds da ((1-a)/s) + first ds da (-a/s)) =
    s*dss + 8*ds + (a*(1-a)*daa + 4*(1-2*a)*da)/s := by
  unfold first second
  field_simp
  ring

theorem jacobiFlux (a : ℝ) :
    deriv (fun u : ℝ ↦ u^4*(1-u)^4) a =
      a^3*(1-a)^3 * (4*(1-2*a)) := by
  rw [(((hasDerivAt_id' a).fun_pow 4).fun_mul
       (((hasDerivAt_id' a).const_sub 1).fun_pow 4)).deriv]
  norm_num
  ring

/-- Conjugate the radial operator after the angular eigenvalue
has been inserted. u,v,w are the value and two derivatives of Φ. -/
theorem removePower {s : ℝ} (hs : 0 < s) (n u v w : ℝ) :
    s^3 * (s*(w/s^4 - 8*v/s^5 + 20*u/s^6) +
      8*(v/s^4 - 4*u/s^5) + (s - n*(n+7)/s)*(u/s^4)) =
    w + (1 - (n+4)*(n+3)/s^2)*u := by
  field_simp
  ring

theorem besselOrder (n : ℝ) :
    (n+4-1/2)^2 - 1/4 = (n+4)*(n+3) := by ring

/-- The two-sided normalization after Laplace asymptotics. M and N
are the Jacobi moment and squared norm. -/
theorem besselNorm {M N C : ℝ} (amplitude : C^2 / (2*π) = 4*M^2/N) :
    C^2 = (4*π/3) * (6*M^2/N) := by
  rw [div_eq_iff (by positivity : 2*π ≠ 0)] at amplitude
  rw [amplitude]
  ring

theorem exteriorContractions {c : ℝ} (hc : 0 < c) (u v : ℝ) :
    48*π^2/c * (2*(c*u/(48*π))*(c*v/(48*π))) = c/24 * (u*v) := by
  field_simp
  ring

theorem gramCancellation {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (P : ℝ) :
    -4 * ((-12*π^2/c)*(1+r/c)*(c/(c+r))*P) = 48*π^2/c * P := by
  field_simp
  ring

/-- Energy uses one power of the inverse ratio after cancellation. -/
theorem energyFactor {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    (-12*π^2/c)^2 * (1+r/c) * (c/(c+r))^2 * (2*(c/(48*π^2))^2) =
      1/8 * (c/(c+r)) := by
  field_simp
  ring

end
end AreaAlgebra.GreenHankel
