import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two ingredients of the fixed-band lower bound

A residual orthogonal to the first cosine modes annihilates all the
weighted moments used to construct the compact primitive. A quadratic
translation law costs at most a quadratic factor in the derivative
order. Localization, the translation law and the analytic bounds on
the band and the residual are supplied in the article.
-/

open Real

namespace AreaAlgebra.BandLower

noncomputable def mode (n : ℕ) : C(ℝ, ℝ) :=
  ⟨fun x ↦ cos (n*x), continuous_cos.comp (continuous_const.mul continuous_id)⟩

noncomputable def sine : C(ℝ, ℝ) := ⟨sin, continuous_sin⟩

theorem shift (k : ℕ) :
    mode 1 * mode (k+1) + mode 1 * mode (k+1) = mode k + mode (k+2) := by
  ext x
  simp only [mode, ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.coe_mk]
  push_cast
  rw [show (k:ℝ)*x = (k+1:ℝ)*x-x by ring,
      show (k+2:ℝ)*x = (k+1:ℝ)*x+x by ring, one_mul, cos_sub, cos_add]
  ring

theorem powers (T : C(ℝ, ℝ) →ₗ[ℝ] ℝ) {N : ℕ} (h : ∀ n ≤ N, T (mode n) = 0)
    (j k : ℕ) (hj : j+k ≤ N) : T (mode 1 ^ j * mode k) = 0 := by
  induction j generalizing k with
  | zero => simpa only [pow_zero, one_mul] using h k (by omega)
  | succ j ih =>
    rw [pow_succ, mul_assoc]
    cases k with
    | zero =>
      have hz : mode 0 = 1 := by ext x; simp [mode]
      rw [hz,mul_one]
      exact ih 1 (by omega)
    | succ k =>
      have he := congrArg (fun f ↦ T (mode 1 ^ j * f)) (shift k)
      rw [mul_add, map_add, mul_add, map_add, ih k (by omega), ih (k+2) (by omega)] at he
      linarith only [he]

theorem weighted (T : C(ℝ, ℝ) →ₗ[ℝ] ℝ) {N : ℕ} (h : ∀ n ≤ N, T (mode n) = 0)
    (j l : ℕ) (hj : j+2*l ≤ N) : T (mode 1 ^ j * sine ^ (2*l)) = 0 := by
  induction l generalizing j with
  | zero =>
    have hz : mode 0 = 1 := by ext x; simp [mode]
    have he := powers T h j 0 (by omega)
    simpa only [Nat.mul_zero, pow_zero, hz] using he
  | succ l ih =>
    have hs : sine^2 = 1 - mode 1 ^ 2 := by
      ext x
      simp [sine, mode, sin_sq]
    rw [Nat.mul_succ, pow_add, hs]
    have hi : mode 1 ^ j * (sine ^ (2*l) * (1 - mode 1^2)) =
        mode 1 ^ j * sine ^ (2*l) - mode 1 ^ (j+2) * sine ^ (2*l) := by
      rw [pow_add]
      ring
    rw [hi, map_sub, ih j (by omega), ih (j+2) (by omega), sub_zero]

/-- The factor sin^13 comes from the potential. The fourteenth power
comes from the Jacobian. At the final moment the degree is m+13. -/
theorem annihilation (T : C(ℝ, ℝ) →ₗ[ℝ] ℝ) {m : ℕ}
    (h : ∀ n ≤ m+13, T (mode n) = 0) {j : ℕ} (hj : j < m) :
    T (mode 1 ^ j * sine ^ 14) = 0 := weighted T h j 7 (by omega)

/-- If the first m raw moments vanish, any power of the shifted
coordinate of degree below m pairs to zero. This applies to the kernel
of the m-fold primitive to the right of the interval. -/
theorem shiftedMoments (T : C(ℝ, ℝ) →ₗ[ℝ] ℝ) (X : C(ℝ, ℝ)) (z : ℝ)
    {m : ℕ} (hm : ∀ j < m, T (X^j) = 0)
    (n j : ℕ) (h : j+n < m) :
    T (X^j * (z • (1 : C(ℝ, ℝ)) - X)^n) = 0 := by
  induction n generalizing j with
  | zero => rw [pow_zero,mul_one,hm j (by omega)]
  | succ n ih =>
    let Y := z • (1 : C(ℝ, ℝ)) - X
    have hu : X^j * Y^(n+1) = z • (X^j * Y^n) - X^(j+1) * Y^n := by
      rw [pow_succ, show Y = z • (1 : C(ℝ, ℝ)) - X from rfl, mul_sub, mul_smul_comm,
        mul_one, mul_sub, mul_smul_comm, pow_succ]
      ring
    rw [hu,map_sub,map_smul,ih j (by omega),ih (j+1) (by omega),smul_zero,sub_zero]

theorem primitiveSupport (T : C(ℝ, ℝ) →ₗ[ℝ] ℝ) (X : C(ℝ, ℝ)) (z : ℝ)
    {m : ℕ} (hm : ∀ j < m+1, T (X^j) = 0) :
    T ((z • (1 : C(ℝ, ℝ)) - X)^m) = 0 := by
  simpa only [pow_zero, one_mul] using shiftedMoments T X z hm m 0 (by omega)

/-- Exact integral of the nonnegative convolution kernel over a
length 2a. Together with Young's inequality this supplies the factorial. -/
theorem primitiveMass (a : ℝ) (n : ℕ) :
    (∫ x in (0:ℝ)..2*a, x^n / (n.factorial:ℝ)) =
      (2*a)^(n+1) / ((n+1).factorial:ℝ) := by
  rw [intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
  push_cast
  rw [zero_pow (by omega : n+1 ≠ 0), sub_zero]
  field_simp

section Derivatives

abbrev Jet := ℕ → ℝ → ℝ

def Derivatives (a : Jet) : Prop := ∀ n t, HasDerivAt (a n) (a (n+1) t) t

variable {a b c : Jet}

noncomputable def quadratic (a b c : Jet) (t : ℝ) :=
  a 0 t + t*b 0 t + t^2*c 0 t

/-- At derivative order n+2 the translation polynomial can contribute
only the three indicated coefficient derivatives. -/
noncomputable def expansion (a b c : Jet) (n : ℕ) (t : ℝ) :=
  a (n+2) t + (n+2:ℝ)*b (n+1) t + (n+2:ℝ)*(n+1)*c n t
    + t*(b (n+2) t + 2*(n+2:ℝ)*c (n+1) t) + t^2*c (n+2) t

theorem first (ha : Derivatives a) (hb : Derivatives b) (hc : Derivatives c) :
    deriv (quadratic a b c) = fun t ↦
      a 1 t + b 0 t + t * b 1 t + 2*t*c 0 t + t^2*c 1 t := by
  funext t
  have ht := hasDerivAt_id' t
  have hd := ((ha 0 t).add (ht.fun_mul (hb 0 t))).add ((ht.pow 2).fun_mul (hc 0 t))
  unfold quadratic
  refine hd.deriv.trans ?_
  simp
  ring

theorem derivatives (ha : Derivatives a) (hb : Derivatives b) (hc : Derivatives c)
    (n : ℕ) : iteratedDeriv (n+2) (quadratic a b c) = expansion a b c n := by
  induction n with
  | zero =>
    funext t
    rw [iteratedDeriv_succ, iteratedDeriv_one, first ha hb hc]
    have ht := hasDerivAt_id' t
    have hd := ((((ha 1 t).add (hb 0 t)).add (ht.fun_mul (hb 1 t))).add
      ((ht.const_mul (2:ℝ)).fun_mul (hc 0 t))).add ((ht.pow 2).fun_mul (hc 1 t))
    refine hd.deriv.trans ?_
    simp [expansion]
    ring
  | succ n ih =>
    rw [show n.succ+2 = n+2+1 by omega, iteratedDeriv_succ, ih]
    funext t
    have ht := hasDerivAt_id' t
    have hd := ((((ha (n+2) t).add ((hb (n+1) t).const_mul (n+2:ℝ))).add
      ((hc n t).const_mul ((n+2:ℝ)*(n+1)))).add
        (ht.fun_mul ((hb (n+2) t).add ((hc (n+1) t).const_mul (2*(n+2:ℝ)))))).add
          ((ht.pow 2).fun_mul (hc (n+2) t))
    unfold expansion
    refine hd.deriv.trans ?_
    simp
    ring

theorem detector (ha : Derivatives a) (hb : Derivatives b) (hc : Derivatives c)
    (n : ℕ) {B : ℝ} (h₀ : |a (n+2) 0| ≤ B) (h₁ : |b (n+1) 0| ≤ B)
    (h₂ : |c n 0| ≤ B) :
    |iteratedDeriv (n+2) (quadratic a b c) 0| ≤ (1+(n+2:ℝ)^2)*B := by
  rw [derivatives ha hb hc]
  simp only [expansion,zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (le_refl _)).trans ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n+2:ℝ)),
      abs_of_nonneg (by positivity : 0 ≤ (n+2:ℝ)*(n+1))]
  linarith only [h₀, mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (n+2:ℝ)),
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (n+2:ℝ)*(n+1))]

end Derivatives

end AreaAlgebra.BandLower
