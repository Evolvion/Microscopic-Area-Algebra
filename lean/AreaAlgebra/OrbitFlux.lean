import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spacelike graphs in the Hankel model

Pointwise identities for the wave equation, the energy flux through
a graph and convergence of the sector norms. The construction of the
classical wave and integration of the conservation law are separate.
-/
open Real Filter Topology
namespace AreaAlgebra.OrbitFlux

/-- The center divided by the radius speed remains uniformly below
one in modulus when both outward endpoint speeds are positive. -/
theorem slope {u v m M : ℝ} (hm : 0 < m)
    (hu : m ≤ u) (hv : m ≤ v) (hu' : u ≤ M) (hv' : v ≤ M) :
    |(u-v)/(u+v)| ≤ (M-m)/(M+m) ∧ (M-m)/(M+m) < 1 := by
  have hp : 0 < M+m := by linarith
  have hq : 0 < u+v := by linarith
  rw [abs_div, abs_of_pos hq, div_le_div_iff₀ hq hp, div_lt_iff₀ hp]
  constructor
  · rcases le_total u v with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ M by linarith),
        mul_le_mul_of_nonneg_left hv' hm.le]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ M by linarith),
        mul_le_mul_of_nonneg_left hu' hm.le]
  · linarith

/-- Local divergence of energy for a real wave with static potential. -/
theorem conservation (u t r tt rr tr V : ℝ) (pde : tt - rr + V*u = 0) :
    t*tt + r*tr + V*u*t - (tr*r + t*rr) = 0 := by
  linear_combination t * pde

theorem flux (t r u V : ℝ) (hV : 0 ≤ V) :
    |-(t*r)| ≤ (t^2+r^2+V*u^2)/2 := by
  rw [abs_neg, abs_le]
  constructor <;> nlinarith [sq_nonneg (t+r), sq_nonneg (t-r), mul_nonneg hV (sq_nonneg u)]

/-- Flux on an arbitrary tilted graph bounds the time trace pointwise. -/
theorem positiveTrace {k v E J T : ℝ}
    (hk : k < 1) (hv : |v| ≤ k) (hc : |J| ≤ E) (he : T ≤ 2*E) :
    (1-k)*T ≤ 2*(E-v*J) := by
  have h : v*J ≤ k*E := (le_abs_self (v*J)).trans (by
    rw [abs_mul]
    exact mul_le_mul hv hc (abs_nonneg J) ((abs_nonneg v).trans hv))
  nlinarith [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hk.le)]

theorem graph {k A T : ℝ} (hk : k < 1) (h : (1-k)*T ≤ 2*A) :
    T ≤ 2*A/(1-k) := by
  rw [le_div_iff₀ (sub_pos.mpr hk), mul_comm]
  exact h

/-- After differentiating with respect to the moving upper endpoint
only one of the two oscillatory phases remains. -/
theorem phase (p a b : ℝ) :
    ((-p*sin a)*cos b + cos a*(-p*sin b))/2 = -(p/2)*sin (a+b) ∧
    ((p*cos a)*cos b + sin a*(-p*sin b))/2 = (p/2)*cos (a+b) := by
  rw [sin_add, cos_add]
  constructor <;> ring

/-- A uniform high-energy estimate and convergence on compact momentum
sets give norm convergence for a fixed module. -/
theorem highTail {n : ℕ → ℝ} {a : ℝ → ℕ → ℝ} {C : ℝ}
    (hn : ∀ i, 0 ≤ n i)
    (bound : ∀ R : ℝ, 0 < R → ∀ i, n i ≤ a R i + C/R)
    (low : ∀ R : ℝ, 0 < R → Tendsto (a R) atTop (𝓝 0)) :
    Tendsto n atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun _ h ↦ Eventually.of_forall fun i ↦ h.trans_le (hn i), ?_⟩
  intro ε hε
  obtain ⟨R,hR,hs⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (((tendsto_const_nhds (x := C)).div_atTop tendsto_id).eventually_lt_const
      (show 0 < ε/2 by linarith))).exists
  filter_upwards [(low R hR).eventually_lt_const (show 0 < ε/2 by linarith)] with i hi
  change C/R < ε/2 at hs
  linarith [bound R hR i]

/-- Summation of the squared norm errors uses the mass sum, with no
need for Bessel asymptotics uniform in the conformal weight. -/
theorem sumErrors {μ : ℕ → ℝ} {d : ℕ → ℕ → ℝ} {C : ℝ}
    (hμ : Summable μ)
    (h : ∀ k, Tendsto (fun n ↦ d n k) atTop (𝓝 0))
    (major : ∀ n k, |d n k| ≤ C * μ k) :
    Tendsto (fun n ↦ ∑' k, d n k) atTop (𝓝 0) := by
  have hs := tendsto_tsum_of_dominated_convergence (f := d) (g := fun _ ↦ (0:ℝ))
    (hμ.mul_left C) h (Eventually.of_forall fun n k ↦ by
      rw [Real.norm_eq_abs]
      exact major n k)
  simpa using hs

end AreaAlgebra.OrbitFlux
