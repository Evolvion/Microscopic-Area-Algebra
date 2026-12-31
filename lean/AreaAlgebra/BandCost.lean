import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global energy for fixed-band simulation

The local wave approximation, entropy pairing estimate and band synthesis
are analytic inputs. We derive both rapid error limits and the linear
remainder in log energy for the actual rounded degrees. The preliminary
scalar estimates also apply to general limiting degree ratios.
-/

open Filter Real

namespace AreaAlgebra.BandCost

/-- Cancellation of the first n moments leaves only the Taylor remainder.
Here meas is a linear measurement on any vector space of test functions. -/
theorem cancel {X : Type*} [AddCommGroup X] [Module ℝ X]
    (meas : X →ₗ[ℝ] ℝ) (x : X) (p : ℕ → X) (a : ℕ → ℝ) (n : ℕ) (D : ℝ)
    (hm : ∀ i < n, meas (p i) = 0)
    (hr : |meas (x - ∑ i ∈ Finset.range n, a i • p i)| ≤ D) :
    |meas x| ≤ D := by
  have hz : meas (∑ i ∈ Finset.range n, a i • p i) = 0 := by
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [map_smul, hm i (Finset.mem_range.mp hi), smul_zero]
  rwa [map_sub, hz, sub_zero] at hr

/-- A nonzero measured signal left after the local error forces the
square of a factorial in the energy bound. -/
theorem energy (k c M D A x y err : ℝ) (n : ℕ)
    (hk : 0 ≤ k) (hc : 0 ≤ c) (hm : 0 ≤ M) (hd : 0 < D) (ha : 0 < A)
    (hs : 2*c*k ≤ |x|) (he : |x-y| ≤ err) (herr : err ≤ c*k)
    (hband : |y| ≤ D * √M * A^n / (n.factorial:ℝ)) :
    (c*k * (n.factorial:ℝ) / (D*A^n))^2 ≤ M := by
  have hp : (0:ℝ) < n.factorial := by positivity
  have h1 : c*k ≤ D * √M * A^n / (n.factorial:ℝ) := by
    have ht : |x| ≤ |x-y| + |y| := by simpa using abs_add_le (x-y) y
    linarith
  have h2 : c*k * (n.factorial:ℝ) / (D*A^n) ≤ √M := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [(le_div_iff₀ hp).mp h1]
  exact (Real.le_sqrt (by positivity) hm).mp h2

/-- Squeeze the log factorial with an error at most n, without a
separate asymptotic assumption. -/
theorem factorial (n : ℕ) (hn : n ≠ 0) :
    (n:ℝ)*log n - n ≤ log (n.factorial:ℝ) ∧
    log (n.factorial:ℝ) ≤ (n:ℝ)*log n := by
  constructor
  · have hpi : 0 ≤ log (2*π) := log_nonneg (by linarith [pi_gt_three])
    linarith only [Stirling.le_log_factorial_stirling hn, log_natCast_nonneg n, hpi]
  · have h : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
    simpa only [Real.log_pow] using log_le_log (by positivity) h

/-- Degrees growing like a positive multiple of k have logarithms of
the same leading order as log k. -/
theorem degreeLog (N : ℕ → ℕ) (a : ℝ) (ha : 0 < a)
    (hn : Tendsto (fun k : ℕ ↦ (N k:ℝ)/k) atTop (nhds a)) :
    Tendsto (fun k : ℕ ↦ log (N k : ℝ)/log k) atTop (nhds 1) := by
  have ht := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := ((hn.log ha.ne').div_atTop ht).add_const 1
  rw [zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [hn.eventually_const_lt ha, eventually_gt_atTop 1] with k hp hk
  have hk' : (1:ℝ) < k := by exact_mod_cast hk
  have h1 : (N k : ℝ) ≠ 0 := by
    intro h
    rw [h,zero_div] at hp
    exact (lt_irrefl _ hp)
  have h2 : (k:ℝ) ≠ 0 := by linarith
  have h3 := (Real.log_pos hk').ne'
  change log ((N k:ℝ)/k)/log k + 1 = _
  rw [Real.log_div h1 h2]
  field_simp
  ring

/-- Taking two logarithmic factorials allows any fixed linear error. -/
theorem rate (N : ℕ → ℕ) (a C : ℝ) (ha : 0 < a)
    (hn : Tendsto (fun k : ℕ ↦ (N k:ℝ)/k) atTop (nhds a)) :
    Tendsto (fun k : ℕ ↦ (2*log ((N k).factorial:ℝ) + C*k)/(k*log (k:ℝ)))
      atTop (nhds (2*a)) := by
  have ht : Tendsto (fun k : ℕ ↦ log (k:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hmain := (hn.mul (degreeLog N a ha hn)).const_mul 2
  rw [mul_one] at hmain
  have hC := (tendsto_const_nhds (x := C)).div_atTop ht
  have hlow := (hmain.sub ((hn.div_atTop ht).const_mul 2)).add hC
  have hupp := hmain.add hC
  rw [mul_zero, sub_zero, add_zero] at hlow
  rw [add_zero] at hupp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [hn.eventually_const_lt ha, eventually_gt_atTop 1] with k hp hk
    have hk' : (1:ℝ) < k := by exact_mod_cast hk
    have ht' := Real.log_pos hk'
    have hz : N k ≠ 0 := by intro h; simp [h] at hp
    field_simp
    linarith only [(factorial (N k) hz).1]
  · filter_upwards [hn.eventually_const_lt ha, eventually_gt_atTop 1] with k hp hk
    have hk' : (1:ℝ) < k := by exact_mod_cast hk
    have ht' := Real.log_pos hk'
    have hz : N k ≠ 0 := by intro h; simp [h] at hp
    field_simp
    linarith only [(factorial (N k) hz).2]

/-- Sharp leading coefficient from factorial bounds with slopes
arbitrarily close to R. No optimizer need attain the energy infimum. -/
theorem sharp (R : ℝ) (E : ℕ → ℝ)
    (lower : ∀ b < R, ∃ (N : ℕ → ℕ) (a C : ℝ), 0 < a ∧ b < a ∧
      Tendsto (fun k : ℕ ↦ (N k:ℝ)/k) atTop (nhds a) ∧
      ∀ᶠ k in atTop, 2*log ((N k).factorial:ℝ) + C*k ≤ log (E k))
    (upper : ∀ b > R, ∃ (N : ℕ → ℕ) (a C : ℝ), 0 < a ∧ a < b ∧
      Tendsto (fun k : ℕ ↦ (N k:ℝ)/k) atTop (nhds a) ∧
      ∀ᶠ k in atTop, log (E k) ≤ 2*log ((N k).factorial:ℝ) + C*k) :
    Tendsto (fun k : ℕ ↦ log (E k)/(k*log (k:ℝ))) atTop (nhds (2*R)) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨N,a,C,ha,hx',hn,h⟩ := lower (x/2) (by linarith)
    have ht := (rate N a C ha hn).eventually_const_lt (show x < 2*a by linarith)
    filter_upwards [ht,h] with k hk hb
    exact hk.trans_le (div_le_div_of_nonneg_right hb
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)))
  · intro x hx
    obtain ⟨N,a,C,ha,hx',hn,h⟩ := upper (x/2) (by linarith)
    have ht := (rate N a C ha hn).eventually_lt_const (show 2*a < x by linarith)
    filter_upwards [ht,h] with k hk hb
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hb
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))) hk

/-- Order of the primitive in the lower estimate. -/
noncomputable def lowerDegree (R : ℝ) (k : ℕ) : ℕ :=
  ⌊(R - 4 * (k:ℝ)^(-(1/4):ℝ)) * k⌋₊

/-- Truncation degree in the upper estimate. -/
noncomputable def upperDegree (R : ℝ) (k : ℕ) : ℕ :=
  let d := (k:ℝ)^(-(1/4):ℝ)
  ⌈(1+d)^2 * (R+d) * k⌉₊

/-- The actual floor and ceiling, including their rounding errors,
fit a common band of width (3R+5) k^(3/4) around Rk. -/
theorem degreeWindow {R : ℝ} {k : ℕ} (hr : 0 < R) (hk : 1 ≤ (k:ℝ)) :
    |(lowerDegree R k:ℝ) - R*k| ≤ (3*R+5) * (k:ℝ)^(3/4:ℝ) ∧
    |(upperDegree R k:ℝ) - R*k| ≤ (3*R+5) * (k:ℝ)^(3/4:ℝ) := by
  let d := (k:ℝ)^(-(1/4):ℝ)
  have hp : (0:ℝ) < k := by linarith
  have hd : 0 < d := Real.rpow_pos_of_pos hp _
  have hu : d ≤ 1 := by
    simpa [d] using Real.rpow_le_rpow_of_exponent_le hk (show (-(1/4):ℝ) ≤ 0 by norm_num)
  have he : d * k = (k:ℝ)^(3/4:ℝ) := by
    have h := Real.rpow_add hp (-(1/4):ℝ) 1
    norm_num at h
    exact h.symm
  have hone : 1 ≤ d * k := by
    rw [he]
    exact Real.one_le_rpow hk (by norm_num)
  have hrk : 0 ≤ R * (d*k) := by positivity
  have hdk : 0 ≤ d * (k:ℝ) := by positivity
  rw [← he]
  constructor
  · have hs : (⌊(R-4*d)*k⌋₊:ℝ) ≤ R*k := by
      have hm := Nat.floor_mono (show (R-4*d)*k ≤ R*k by linarith only [hdk])
      exact (Nat.cast_le.mpr hm).trans (Nat.floor_le (by positivity))
    unfold lowerDegree
    change |(⌊(R-4*d)*k⌋₊:ℝ) - R*k| ≤ _
    rw [abs_of_nonpos (sub_nonpos.mpr hs)]
    linarith only [Nat.lt_floor_add_one ((R-4*d)*k), hrk, hone]
  · have h1 : (1+d)^2 ≤ 1+3*d := by nlinarith
    have h2 : (1+d)^2 * (R+d) ≤ R+(3*R+4)*d := by
      linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ R+d by positivity),
        mul_le_mul_of_nonneg_left hu hd.le]
    have h3 : R*k ≤ (1+d)^2 * (R+d) * k := by
      apply mul_le_mul_of_nonneg_right _ hp.le
      exact le_trans (show R ≤ R+d by linarith)
        (le_mul_of_one_le_left (by positivity) (by nlinarith))
    have hlo := h3.trans (Nat.le_ceil _)
    change |(⌈(1+d)^2 * (R+d) * k⌉₊:ℝ) - R*k| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ (1+d)^2 * (R+d) * k by positivity),
      mul_le_mul_of_nonneg_right h2 hp.le, hone]

/-- Stirling's bound at a separate scale. This does not require the
degree to be positive or to be bounded away from zero relative to k. -/
theorem factorialAt (n : ℕ) {k : ℝ} (hk : 0 < k) :
    n * log k - k ≤ log (n.factorial : ℝ) ∧
    log (n.factorial : ℝ) ≤ n * log k + (n:ℝ)^2 / k := by
  by_cases hn : n = 0
  · simp [hn, hk.le]
  have hp : (0:ℝ) < n := by positivity
  have hlo := Real.log_le_sub_one_of_pos (div_pos hk hp)
  have hhi := Real.log_le_sub_one_of_pos (div_pos hp hk)
  rw [Real.log_div hk.ne' hp.ne'] at hlo
  rw [Real.log_div hp.ne' hk.ne'] at hhi
  have he : (n:ℝ) * (k / n) = k := by field_simp
  have he' : (n:ℝ) * (n / k) = (n:ℝ)^2/k := by ring
  constructor
  · linarith only [he, (factorial n hn).1, mul_le_mul_of_nonneg_left hlo hp.le]
  · linarith only [he', hp, (factorial n hn).2, mul_le_mul_of_nonneg_left hhi hp.le]

/-- At the shrinking margins of the packet construction the degree
error, even multiplied by log k, contributes only a linear term. -/
theorem factorialWindow {R A k : ℝ} {n : ℕ} (hk : 1 ≤ k) (ha : 0 ≤ A)
    (hn : |(n:ℝ) - R*k| ≤ A * k ^ (3/4:ℝ)) :
    (n:ℝ) ≤ (R+A)*k ∧
    R*k*log k - (4*A+1)*k ≤ log (n.factorial : ℝ) ∧
    log (n.factorial : ℝ) ≤ R*k*log k + (4*A+(R+A)^2)*k := by
  have hp : 0 < k := by linarith
  have hpow : k ^ (3/4:ℝ) ≤ k := by
    simpa using Real.rpow_le_rpow_of_exponent_le hk (show (3/4:ℝ) ≤ 1 by norm_num)
  have hnk : (n:ℝ) ≤ (R+A)*k := by
    linarith only [(abs_le.mp hn).2, mul_le_mul_of_nonneg_left hpow ha]
  have hlog : log k ≤ 4 * k ^ (1/4:ℝ) := by
    have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp (1/4:ℝ))
    rw [Real.log_rpow hp] at this
    linarith
  have hdev : |((n:ℝ) - R*k) * log k| ≤ 4*A*k := by
    rw [abs_mul, abs_of_nonneg (Real.log_nonneg hk)]
    refine (mul_le_mul hn hlog (Real.log_nonneg hk) (by positivity)).trans_eq ?_
    have he := (Real.rpow_add hp (3/4:ℝ) (1/4:ℝ)).symm
    norm_num at he
    linear_combination 4 * A * he
  have hsq : (n:ℝ)^2 / k ≤ (R+A)^2 * k := by
    rw [div_le_iff₀ hp]
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg n : (0:ℝ) ≤ n) hnk 2]
  obtain ⟨hl,hu⟩ := factorialAt n hp
  exact ⟨hnk, by linarith only [hl,(abs_le.mp hdev).1],
    by linarith only [hu,hsq,(abs_le.mp hdev).2]⟩

/-- A common linear allowance for the polynomial and exponential
prefactors multiplying either a factorial or its reciprocal. -/
noncomputable def allowance (R A Q : ℝ) (p : ℕ) : ℝ :=
  4*A + 1 + (R+A)^2 + (1+R+A)*log Q + p

/-- Two-sided estimates used at the lower and upper budget, respectively.
The degrees for the two applications may be different. -/
theorem factorialEnvelopes {R A Q k : ℝ} {n : ℕ} (p : ℕ)
    (hk : 1 ≤ k) (ha : 0 ≤ A) (hq : 1 ≤ Q)
    (hn : |(n:ℝ) - R*k| ≤ A * k ^ (3/4:ℝ)) :
    Q*k^p*Q^n/(n.factorial:ℝ) ≤ exp (-(R*k*log k) + allowance R A Q p*k) ∧
    Q*k^p*Q^n*(n.factorial:ℝ) ≤ exp (R*k*log k + allowance R A Q p*k) := by
  obtain ⟨hnk,hl,hu⟩ := factorialWindow hk ha hn
  have hp : 0 < k := by linarith
  have hQ : 0 < Q := by linarith
  have hw : log (Q*k^p*Q^n) ≤ ((1+R+A)*log Q + p)*k := by
    rw [log_mul (by positivity) (by positivity), log_mul hQ.ne' (by positivity),
        log_pow, log_pow]
    have h1 := mul_le_mul_of_nonneg_right hnk (log_nonneg hq)
    have h2 := mul_le_mul_of_nonneg_right hk (log_nonneg hq)
    have h3 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp)
      (Nat.cast_nonneg p : (0:ℝ) ≤ p)
    linarith only [h1,h2,h3,(Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  unfold allowance
  constructor
  · rw [← log_le_iff_le_exp (by positivity), log_div (by positivity) (by positivity)]
    linarith only [hw,hl,mul_nonneg (sq_nonneg (R+A)) hp.le]
  · rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity)]
    linarith only [hw,hu,hp]

/-- Energy ratio at signed displacement Ck from the critical logarithm. -/
noncomputable def budget (R C : ℝ) (k : ℕ) : ℝ :=
  exp (2*R*k*log k + C*k)

/-- The reciprocal factorial wins exponentially at the lower budget. -/
theorem suppressed {R B C M A : ℝ} {k : ℕ} (hc : 2*(B+1) ≤ C)
    (hm : M ≤ 2) (ha : A ≤ exp (-(R*k*log k) + B*k)) :
    A * √(budget R (-C) k * M) ≤ 2 * exp (-(k:ℝ)) := by
  let x := R*k*log k - C*k/2
  have he : budget R (-C) k = exp x ^ 2 := by
    rw [sq, ← exp_add]
    unfold budget x
    congr 1
    ring
  have hb : √(budget R (-C) k * M) ≤ 2*exp x := by
    rw [he, Real.sqrt_le_left (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (show M ≤ 4 by linarith)
      (sq_nonneg (exp x))]
  refine (mul_le_mul ha hb (sqrt_nonneg _) (exp_pos _).le).trans ?_
  rw [← mul_left_comm, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp]
  unfold x
  linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

/-- The extra exponential margin at the upper budget absorbs a fixed
lower bound on the incident energy. -/
theorem affordable {R B C M A : ℝ} {k : ℕ} (hk : 1 ≤ (k:ℝ))
    (hc : 2*(B+1) ≤ C) (hm : 1/2 ≤ M)
    (ha : 0 ≤ A) (hu : A ≤ exp (R*k*log k + B*k)) :
    A^2 ≤ budget R C k * M := by
  have he : 2 * (exp (R*k*log k+B*k))^2 ≤ budget R C k := by
    calc
      _ ≤ exp 1 * exp (R*k*log k+B*k)^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        linarith only [Real.add_one_le_exp 1]
      _ ≤ budget R C k := by
        rw [sq, ← exp_add, ← exp_add, budget, exp_le_exp]
        linarith only [hk, mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hp : 0 ≤ budget R C k := (exp_pos _).le
  linarith only [pow_le_pow_left₀ ha hu 2, he, mul_le_mul_of_nonneg_left hm hp]

/-- The entropy pairing can be degenerate. Only symmetry, bilinearity,
and positivity on the diagonal enter the optimization. The selected
frequency band includes the zero wave. -/
structure Problem (X : Type*) [AddCommGroup X] [Module ℝ X] where
  S : X →ₗ[ℝ] X →ₗ[ℝ] ℝ
  symm : ∀ x y, S x y = S y x
  psd : ∀ x, 0 ≤ S x x
  M : X → ℝ
  nonneg : ∀ x, 0 ≤ M x
  atZero : M 0 = 0
  W : Set X
  zero : (0:X) ∈ W

namespace Problem

variable {X : Type*} [AddCommGroup X] [Module ℝ X] (P : Problem X)

/-- Relative local error at fixed global energy ratio. -/
noncomputable def bestError (f : X) (L : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ g ∈ P.W, P.M g ≤ L * P.M f ∧ y = P.S (g-f) (g-f) / P.S f f}

/-- Least global energy ratio at an absolute local entropy tolerance. -/
noncomputable def cost (f : X) (ε : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ g ∈ P.W, P.S (g-f) (g-f) ≤ ε ∧ y = P.M g / P.M f}

/-- Complete the square at g − (f − h). The comparison packet h can
be chosen for its small pairing with every band wave g. -/
theorem completeSquare (f g h : X) :
    P.S f f - P.S (f-h) (f-h) - 2*P.S g h ≤ P.S (g-f) (g-f) := by
  have hn := P.psd (g - (f-h))
  simp only [map_sub, LinearMap.sub_apply] at hn ⊢
  linarith only [hn, P.symm h g]

/-- Every feasible trial bounds the infimum, which is nonnegative. -/
theorem trial {f g : X} {L : ℝ} (hf : 0 < P.S f f) (hg : g ∈ P.W)
    (hL : P.M g ≤ L * P.M f) :
    0 ≤ P.bestError f L ∧ P.bestError f L ≤ P.S (g-f) (g-f) / P.S f f := by
  let Z := {y : ℝ | ∃ b ∈ P.W, P.M b ≤ L * P.M f ∧ y = P.S (b-f) (b-f) / P.S f f}
  have hit : P.S (g-f) (g-f) / P.S f f ∈ Z := ⟨g,hg,hL,rfl⟩
  have hn : ∀ y ∈ Z, 0 ≤ y := by
    rintro y ⟨b,_,_,rfl⟩
    exact div_nonneg (P.psd _) hf.le
  exact ⟨le_csInf ⟨_,hit⟩ hn, csInf_le ⟨0,hn⟩ hit⟩

/-- The gain over the zero wave is bounded by the local error of h
and the uniform entropy pairing estimate under the global budget. -/
theorem gain {f h : X} {L A : ℝ} (hf : 0 < P.S f f) (hL : 0 ≤ L) (ha : 0 ≤ A)
    (hpair : ∀ g ∈ P.W, |P.S g h| ≤ A * √(P.M g)) :
    0 ≤ 1 - P.bestError f L ∧
    1 - P.bestError f L ≤ (P.S (f-h) (f-h) + 2*A*√(L*P.M f)) / P.S f f := by
  have hz : P.M 0 ≤ L * P.M f := by
    rw [P.atZero]
    exact mul_nonneg hL (P.nonneg _)
  constructor
  · have hb := (P.trial hf P.zero hz).2
    simpa [sub_nonneg, div_self hf.ne'] using hb
  · rw [sub_le_comm]
    apply le_csInf
    · exact ⟨_,0,P.zero,hz,rfl⟩
    rintro _ ⟨g,hg,hmg,rfl⟩
    have hh := (le_abs_self _).trans ((hpair g hg).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmg) ha))
    rw [← div_self hf.ne', ← sub_div, div_le_div_iff_of_pos_right hf]
    linarith only [hh,P.completeSquare f g h]

/-- Strict error separation brackets the cost without assuming an
optimizer for either infimum. -/
theorem bracket {f : X} {ε L U : ℝ} (hf : 0 < P.S f f) (hm : 0 < P.M f)
    (hu : 0 ≤ U) (hlow : ε / P.S f f < P.bestError f L)
    (hhigh : P.bestError f U < ε / P.S f f) :
    L ≤ P.cost f ε ∧ P.cost f ε ≤ U := by
  have hz : P.M 0 ≤ U * P.M f := by
    rw [P.atZero]
    exact mul_nonneg hu hm.le
  obtain ⟨_,⟨g,hg,hmg,rfl⟩,hsg⟩ := exists_lt_of_csInf_lt
    (show {y : ℝ | ∃ g ∈ P.W, P.M g ≤ U * P.M f ∧ y = P.S (g-f) (g-f) / P.S f f}.Nonempty
      from ⟨_,0,P.zero,hz,rfl⟩) hhigh
  have herr := ((div_lt_div_iff_of_pos_right hf).mp hsg).le
  constructor
  · apply le_csInf
    · exact ⟨_,g,hg,herr,rfl⟩
    rintro _ ⟨b,hb,hbε,rfl⟩
    rw [le_div_iff₀ hm]
    by_contra! h
    exact (not_le_of_gt hlow) ((P.trial hf hb h.le).2.trans
      (div_le_div_of_nonneg_right hbε hf.le))
  · refine le_trans (csInf_le ?_ ⟨g,hg,herr,rfl⟩) ((div_le_iff₀ hm).mpr hmg)
    refine ⟨0, ?_⟩
    rintro _ ⟨b,_,_,rfl⟩
    exact div_nonneg (P.nonneg b) hm.le

end Problem

/-- Decay faster than every inverse polynomial. -/
def Rapid (a : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, Tendsto (fun k : ℕ ↦ (k:ℝ)^p * a k) atTop (nhds 0)

/-- Exponential leakage preserves rapid decay. -/
theorem rapidLeak {a : ℕ → ℝ} (ha : Rapid a) :
    Rapid (fun k ↦ a k + 4*exp (-(k:ℝ))) := by
  intro p
  have he := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := (ha p).add (he.const_mul 4)
  rw [mul_zero,add_zero] at hl
  refine hl.congr fun k ↦ ?_
  simp only [Function.comp_apply]
  ring

/-- Normalize a rapidly decreasing absolute error by an entropy
converging to a positive constant. -/
theorem rapidRelative {a s d : ℕ → ℝ} {c : ℝ} (ha : Rapid a)
    (hs : Tendsto s atTop (nhds c)) (hc : 0 < c)
    (hb : ∀ᶠ k in atTop, 0 ≤ d k ∧ d k ≤ a k / s k) : Rapid d := by
  intro p
  have hl := (ha p).div hs hc.ne'
  rw [zero_div] at hl
  apply squeeze_zero' _ _ hl
  · filter_upwards [hb] with k hk
    exact mul_nonneg (by positivity) hk.1
  · filter_upwards [hb] with k hk
    change (k:ℝ)^p * d k ≤ (k:ℝ)^p * a k / s k
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hk.2 (by positivity)

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Analytic inputs of the transition. The two degrees may differ.
The comparison wave h has the vanishing moments. The actual band
trial g supplies the upper bound. An enlarged constant Q ≥ 1 and
a natural exponent p dominate the fixed prefactors on both sides. -/
structure Inputs (P : Problem X) (R : ℝ) (f : ℕ → X) where
  h : ℕ → X
  g : ℕ → X
  Q : ℝ
  p : ℕ
  radius : 0 < R
  factor : 1 ≤ Q
  mass : Tendsto (fun k ↦ P.M (f k)) atTop (nhds 1)
  entropy : Tendsto (fun k ↦ P.S (f k) (f k)) atTop (nhds (R/2))
  comparison : Rapid (fun k ↦ P.S (f k-h k) (f k-h k))
  synthesis : Rapid (fun k ↦ P.S (g k-f k) (g k-f k))
  lower : ∀ᶠ k : ℕ in atTop, ∀ x ∈ P.W,
    |P.S x (h k)| ≤
      Q*(k:ℝ)^p*Q^(lowerDegree R k)/((lowerDegree R k).factorial:ℝ) * √(P.M x)
  upper : ∀ᶠ k : ℕ in atTop, g k ∈ P.W ∧
    P.M (g k) ≤ (Q*(k:ℝ)^p*Q^(upperDegree R k)*((upperDegree R k).factorial:ℝ))^2

namespace Inputs

variable {P : Problem X} {R : ℝ} {f : ℕ → X} (I : Inputs P R f)

/-- Half width of the window in log energy, in units of k. -/
noncomputable def width : ℝ := 2 * (allowance R (3*R+5) I.Q I.p + 1)

theorem width_pos : 0 < I.width := by
  have hr := I.radius
  have hq := log_nonneg I.factor
  unfold width allowance
  positivity

/-- Below the window even the optimal gain over the zero wave is
rapidly decreasing. Above it the optimal relative error is rapidly
decreasing. These statements concern the infima rather than a fixed
choice of optimizer. -/
theorem transition :
    Rapid (fun k ↦ 1 - P.bestError (f k) (budget R (-I.width) k)) ∧
    Rapid (fun k ↦ P.bestError (f k) (budget R I.width k)) := by
  have hR : 0 < R/2 := half_pos I.radius
  have hmarg : 0 ≤ 3*R+5 := by linarith
  have hQ : 0 < I.Q := lt_of_lt_of_le zero_lt_one I.factor
  have hf := I.entropy.eventually_const_lt hR
  constructor
  · apply rapidRelative (rapidLeak I.comparison) I.entropy hR
    filter_upwards [I.lower,hf,I.mass.eventually_lt_const (show (1:ℝ) < 2 by norm_num),
      eventually_ge_atTop 1] with k hl hs hm hk
    have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    have ht := (factorialEnvelopes I.p hk' hmarg I.factor
      (degreeWindow (k := k) I.radius hk').1).1
    have hsmall := suppressed (k := k) (C := I.width) le_rfl hm.le ht
    have hg := P.gain hs (show 0 ≤ budget R (-I.width) k from (exp_pos _).le)
      (by positivity) hl
    refine ⟨hg.1, hg.2.trans (div_le_div_of_nonneg_right ?_ hs.le)⟩
    linarith only [hsmall]
  · apply rapidRelative I.synthesis I.entropy hR
    filter_upwards [I.upper,hf,I.mass.eventually_const_lt (show (1:ℝ)/2 < 1 by norm_num),
      eventually_ge_atTop 1] with k hu hs hm hk
    have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    have ht := (factorialEnvelopes I.p hk' hmarg I.factor
      (degreeWindow (k := k) I.radius hk').2).2
    have hfit := affordable (k := k) (C := I.width) hk' le_rfl hm.le (by positivity) ht
    exact P.trial hs hu.1 (hu.2.trans hfit)

/-- Any tolerance which stays below a fixed fraction of the vacuum error
and above an inverse polynomial lies between the same two budgets. -/
theorem costWindow {ε : ℕ → ℝ} {δ c : ℝ} {p : ℕ} (hδ : δ < 1) (hc : 0 < c)
    (ht : ∀ᶠ k : ℕ in atTop, c ≤ (k:ℝ)^p * ε k ∧ ε k ≤ δ * P.S (f k) (f k)) :
    ∀ᶠ k in atTop,
      budget R (-I.width) k ≤ P.cost (f k) (ε k) ∧
      P.cost (f k) (ε k) ≤ budget R I.width k := by
  obtain ⟨hl,hu⟩ := I.transition
  have ha := (hl 0).eventually_lt_const (sub_pos.mpr hδ)
  have he := (hu p).mul I.entropy
  rw [zero_mul] at he
  filter_upwards [ht, ha, he.eventually_lt_const hc,
    I.entropy.eventually_const_lt (half_pos I.radius),
    I.mass.eventually_const_lt zero_lt_one, eventually_gt_atTop 0]
    with k hε hlo hhi hs hm hk
  apply P.bracket hs hm (exp_pos _).le
  · have hb := (div_le_iff₀ hs).mpr hε.2
    rw [pow_zero, one_mul] at hlo
    exact hb.trans_lt (by linarith only [hlo])
  · rw [lt_div_iff₀ hs]
    apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ (k:ℝ)^p by positivity)
    rw [← mul_assoc]
    exact hhi.trans_le hε.1

include I

/-- Linear remainder in log energy from the transition and the
two error thresholds, with no minimizer hypothesis. -/
theorem linearRemainder {ε : ℕ → ℝ} {δ c : ℝ} {p : ℕ} (hδ : δ < 1) (hc : 0 < c)
    (ht : ∀ᶠ k : ℕ in atTop, c ≤ (k:ℝ)^p * ε k ∧ ε k ≤ δ * P.S (f k) (f k)) :
    (fun k : ℕ ↦ log (P.cost (f k) (ε k)) - 2*R*k*log k)
      =O[atTop] (fun k ↦ (k:ℝ)) := by
  apply Asymptotics.IsBigO.of_bound I.width
  filter_upwards [I.costWindow hδ hc ht] with k hb
  have hpos : 0 < P.cost (f k) (ε k) := lt_of_lt_of_le (exp_pos _) hb.1
  have hl := log_le_log (exp_pos _) hb.1
  have hu := log_le_log hpos hb.2
  rw [log_exp] at hl
  rw [budget,log_exp] at hu
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg k)]
  exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hu]⟩

/-- Absolute tolerance k^(-p) for an arbitrary real p > 0. -/
theorem powerTolerance (p : ℝ) (hp : 0 < p) :
    (fun k : ℕ ↦ log (P.cost (f k) ((k:ℝ)^(-p))) - 2*R*k*log k)
      =O[atTop] (fun k ↦ (k:ℝ)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt p
  apply I.linearRemainder (ε := fun k ↦ (k:ℝ)^(-p)) (p := n)
    (show (1:ℝ)/2 < 1 by norm_num) zero_lt_one
  have hr := I.radius
  have ht := (tendsto_rpow_neg_atTop hp).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_lt_const (show 0 < R/8 by linarith),
    I.entropy.eventually_const_lt (show R/4 < R/2 by linarith), eventually_ge_atTop 1]
    with k he hs hk
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  constructor
  · rw [← Real.rpow_natCast, ← Real.rpow_add (show 0 < (k:ℝ) by linarith)]
    exact Real.one_le_rpow hk' (by linarith)
  · change (k:ℝ)^(-p) < R/8 at he
    linarith only [hs,he]

/-- Fixed relative tolerance strictly between zero and one. -/
theorem relativeTolerance (δ : ℝ) (hd : 0 < δ) (hu : δ < 1) :
    (fun k : ℕ ↦ log (P.cost (f k) (δ * P.S (f k) (f k))) - 2*R*k*log k)
      =O[atTop] (fun k ↦ (k:ℝ)) := by
  have hr := I.radius
  apply I.linearRemainder (ε := fun k ↦ δ * P.S (f k) (f k)) (p := 0)
    hu (show 0 < δ * (R/4) by positivity)
  filter_upwards [I.entropy.eventually_const_lt (show R/4 < R/2 by linarith)]
    with k hs
  rw [pow_zero, one_mul]
  exact ⟨mul_le_mul_of_nonneg_left hs.le hd.le, le_rfl⟩

end Inputs

end AreaAlgebra.BandCost
