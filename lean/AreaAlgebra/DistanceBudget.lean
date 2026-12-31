import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separating a projection from an outer algebra with finite energy

The state variable can be restricted to states of finite mean energy. We
only need a vacuum and closure under mixing with it. The field estimates
supply an approximant and a single displaced state that tests every
approximant. Here we pass to the actual infimal energy-constrained error,
including small budgets and the high-energy limit.
-/

open Filter Real

namespace AreaAlgebra.DistanceBudget

/-- Energy is measured in units of inverse smearing width. The error
is the expectation of the squared modulus of the approximation error. -/
structure Experiment (X S : Type*) where
  energy : S → ℝ
  error : X → S → ℝ
  nonneg : ∀ x ρ, 0 ≤ error x ρ
  vacuum : S
  zero : energy vacuum = 0
  dilute : ∀ (ρ : S) (p : ℝ), 0 ≤ p → p ≤ 1 →
    ∃ ν : S, energy ν = p * energy ρ ∧
      ∀ x, error x ν = p * error x ρ + (1-p) * error x vacuum
  half : ∃ x, ∀ ρ, error x ρ ≤ 1/4

namespace Experiment

variable {X S : Type*} (P : Experiment X S)

def bounds (Λ : ℝ) : Set ℝ :=
  {u | ∃ x, ∀ ρ, P.energy ρ ≤ Λ → P.error x ρ ≤ u}

noncomputable def distance (Λ : ℝ) : ℝ := √(sInf (P.bounds Λ))

theorem quarter (Λ : ℝ) : (1:ℝ)/4 ∈ P.bounds Λ := by
  obtain ⟨x,h⟩ := P.half
  exact ⟨x,fun ρ _ ↦ h ρ⟩

theorem admissible {Λ u : ℝ} (hΛ : 0 ≤ Λ) (h : u ∈ P.bounds Λ) :
    0 ≤ u := by
  obtain ⟨x,hx⟩ := h
  exact (P.nonneg x P.vacuum).trans (hx P.vacuum (P.zero ▸ hΛ))

theorem upper {Λ u : ℝ} (hΛ : 0 ≤ Λ) (hu : 0 ≤ u)
    (h : u^2 ∈ P.bounds Λ) : P.distance Λ ≤ u := by
  have hb : BddBelow (P.bounds Λ) :=
    ⟨0,fun _ hy ↦ P.admissible hΛ hy⟩
  exact (Real.sqrt_le_iff).mpr ⟨hu,csInf_le hb h⟩

theorem halfBound {Λ : ℝ} (hΛ : 0 ≤ Λ) : P.distance Λ ≤ 1/2 := by
  apply P.upper hΛ (by norm_num)
  rw [show ((1:ℝ)/2)^2=1/4 by norm_num]
  exact P.quarter Λ

theorem witness {Λ a : ℝ} (ρ : S) (he : P.energy ρ ≤ Λ)
    (ha : ∀ x, a^2 ≤ P.error x ρ) : a ≤ P.distance Λ := by
  have hl : a^2 ≤ sInf (P.bounds Λ) := by
    refine le_csInf ⟨_,P.quarter Λ⟩ ?_
    rintro u ⟨x,hx⟩
    exact (ha x).trans (hx ρ he)
  exact (le_abs_self a).trans ((Real.sqrt_sq_eq_abs _).ge.trans (Real.sqrt_le_sqrt hl))

/-- The state used in the lower bound is independent of the approximant. -/
theorem mixture {Λ p a : ℝ} (ρ : S) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (he : p * P.energy ρ ≤ Λ) (ha : ∀ x, a^2 ≤ P.error x ρ) :
    a * √p ≤ P.distance Λ := by
  obtain ⟨ν,hν,hx⟩ := P.dilute ρ p hp hp'
  apply P.witness ν (hν.le.trans he)
  intro x
  rw [mul_pow,Real.sq_sqrt hp,hx,mul_comm (a^2)]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (ha x) hp)
    (mul_nonneg (sub_nonneg.mpr hp') (P.nonneg _ _))

/-- A witness at inverse-square energy implies the lower bound throughout
the low- and high-energy regimes. -/
theorem lower {Λ σ C a : ℝ} (hΛ : 0 ≤ Λ) (hs : 0 < σ) (hc : 1 ≤ C)
    (ρ : S) (he : P.energy ρ ≤ C/σ^2) (ha : ∀ x, a^2 ≤ P.error x ρ) :
    a / √C * min 1 (σ * √Λ) ≤ P.distance Λ := by
  let m := min 1 (σ * √Λ)
  have hc' : 0 < C := by linarith
  have hm : 0 ≤ m := le_min (by norm_num) (by positivity)
  have hm1 : m ≤ 1 := min_le_left _ _
  have ht : m^2 ≤ σ^2 * Λ := by
    have := pow_le_pow_left₀ hm (show m ≤ σ * √Λ from min_le_right _ _) 2
    rwa [mul_pow,Real.sq_sqrt hΛ] at this
  have hp : 0 ≤ m^2/C := by positivity
  have hp' : m^2/C ≤ 1 := (div_le_iff₀ hc').mpr (by nlinarith)
  have hb : m^2/C * P.energy ρ ≤ Λ := by
    calc
      _ ≤ m^2/C * (C/σ^2) := mul_le_mul_of_nonneg_left he hp
      _ = m^2/σ^2 := by field_simp
      _ ≤ Λ := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h := P.mixture ρ hp hp' hb ha
  rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hm] at h
  change a / √C * m ≤ _
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact h

/-- The fixed outer projection is an admissible trial. -/
theorem translated {Λ σ A : ℝ} (hΛ : 1 ≤ Λ) (hs : 0 ≤ σ) (ha : 0 ≤ A)
    (x : X) (h : ∀ ρ, P.error x ρ ≤ 2*A^2*σ^2*(1+P.energy ρ)) :
    P.distance Λ ≤ min (1/2) (2*A*σ*√Λ) := by
  have h0 : 0 ≤ Λ := by linarith
  refine le_min (P.halfBound h0) (P.upper h0 (by positivity) ⟨x,?_⟩)
  intro ρ he
  rw [mul_pow,Real.sq_sqrt h0]
  have h' : 1 + P.energy ρ ≤ 2 * Λ := by linarith
  exact (h ρ).trans ((mul_le_mul_of_nonneg_left h' (by positivity :
    0 ≤ 2*A^2*σ^2)).trans_eq (by ring))

/-- Resolving a nonzero prescribed gap forces a minimum test energy. -/
theorem requiredEnergy {Λ σ A δ : ℝ} (hΛ : 1 ≤ Λ) (hs : 0 < σ)
    (ha : 0 < A) (hd : 0 ≤ δ)
    (x : X) (h : ∀ ρ, P.error x ρ ≤ 2*A^2*σ^2*(1+P.energy ρ))
    (seen : δ ≤ P.distance Λ) : (δ/(2*A*σ))^2 ≤ Λ := by
  have h0 : 0 ≤ Λ := by linarith
  have bound := seen.trans ((P.translated hΛ hs.le ha.le x h).trans (min_le_right _ _))
  have hsqrt : δ / (2*A*σ) ≤ √Λ :=
    (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm (√Λ)])
  exact (pow_le_pow_left₀ (by positivity) hsqrt 2).trans_eq (Real.sq_sqrt h0)

/-- No dilution is necessary above the witness energy. -/
theorem saturation {ι : Type*} {l : Filter ι}
    (Λ a : ι → ℝ) (ψ : ι → S)
    (hΛ : ∀ᶠ i in l, 0 ≤ Λ i)
    (he : ∀ᶠ i in l, P.energy (ψ i) ≤ Λ i)
    (ha : ∀ᶠ i in l, ∀ x, a i ^ 2 ≤ P.error x (ψ i))
    (lim : Tendsto a l (nhds (1/2))) :
    Tendsto (fun i ↦ P.distance (Λ i)) l (nhds (1/2)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds ?_ ?_
  · filter_upwards [he,ha] with i hi hi'
    exact P.witness (ψ i) hi hi'
  · filter_upwards [hΛ] with i hi
    exact P.halfBound hi

end Experiment

namespace Joint

/-- Symmetric qubit error for squared overlap q. -/
noncomputable def gap (q : ℝ) : ℝ := (√q + √(1-q) - 1) / (2*√2)

/-- A bound uniform down to parallel directions. -/
theorem linear {t : ℝ} (h : t^2/2 ≤ Real.log 2) :
    t/10 ≤ gap (Real.exp (-(t^2/2))) := by
  let q := Real.exp (-(t^2/2))
  have hq : 0 < q := Real.exp_pos _
  have hx : q ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hlo : 1/2 ≤ q := by
    dsimp [q]
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) ((Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)).mp h)
  have hdiff : t^2/4 ≤ 1-q := by
    have hab := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t^2/2)) hq.le
    rw [show Real.exp (t^2/2) * q = 1 by
      unfold q
      rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]] at hab
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hlo)]
  have hs : (√q)^2 = q := Real.sq_sqrt hq.le
  have hr : (√(1-q))^2 = 1-q := Real.sq_sqrt (sub_nonneg.mpr hx)
  have h2 : (√2)^2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  have hb : √2 ≤ (3:ℝ)/2 := by nlinarith
  have hsum : √q+√(1-q) ≤ √2 := by nlinarith [sq_nonneg (√q-√(1-q)), Real.sqrt_nonneg 2]
  have hprod : t/2 ≤ √2 * √q * √(1-q) := by
    have ht' : t/2 ≤ √(1-q) := by nlinarith [Real.sqrt_nonneg (1-q)]
    have ht'' : 1 ≤ √2 * √q := by
      have hh : (√2 * √q)^2 = 2*q := by rw [mul_pow,h2,hs]
      nlinarith [show 0 ≤ √2 * √q by positivity]
    exact ht'.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) ht'')
  change t/10 ≤ gap q
  rw [gap,le_div_iff₀ (by positivity)]
  have hroot : 1 ≤ √q + √(1-q) := by
    nlinarith [Real.sqrt_nonneg q, Real.sqrt_nonneg (1-q),
      mul_nonneg (Real.sqrt_nonneg q) (Real.sqrt_nonneg (1-q))]
  have haux : t ≤ √2 * ((√q+√(1-q))^2-1) := by
    have heq : (√q+√(1-q))^2-1 = 2*√q*√(1-q) := by nlinarith
    rw [heq]
    nlinarith
  have hmain : t*√2 ≤ 2*((√q+√(1-q))^2-1) := by
    have h' := mul_le_mul_of_nonneg_right haux (Real.sqrt_nonneg 2)
    rwa [mul_right_comm (√2),← sq,h2] at h'
  nlinarith [mul_nonneg (sub_nonneg.mpr hroot) (sub_nonneg.mpr (hsum.trans hb))]

/-- Pull a worst-case probability guarantee back from diluted probes. -/
theorem dilute {p e a m z : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hz : |z| ≤ e) (hm : |m| ≤ e) (hmix : m=p*a+(1-p)*z) :
    |a| ≤ (2/p-1)*e := by
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  obtain ⟨hl',hu'⟩ := abs_le.mp hm
  rw [show (2/p-1)*e=(2-p)*e/p by field_simp,abs_le]
  constructor
  · rw [← neg_div,div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hp1)]
  · rw [le_div_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hp1)]

/-- Choose a displacement affordable at the specified budget. The term
Bσ is the uniform error of translating the projection on the test plane. -/
theorem budget {M C B σ Λ e : ℝ} (hM : 1 ≤ M) (hC : 0 ≤ C)
    (hMC : 2*C ≤ M^2) (hs : 0 < σ) (hL : M^2 ≤ Λ)
    (hsmall : 20*B*σ ≤ 1) (hlarge : 20*B*M ≤ √Λ)
    (plane : ∀ t : ℝ, 0 < t → t ≤ 1 → C*(1+t^2/σ^2) ≤ Λ →
      gap (Real.exp (-(t^2/2))) - B*σ ≤ e) :
    min 1 (σ*√Λ)/(20*M) ≤ e := by
  let t := min 1 (σ*√Λ/M)
  have hp : 0 < M := by linarith
  have hp' : 0 < Λ := lt_of_lt_of_le (by positivity) hL
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t^2 ≤ σ^2*Λ/M^2 := by
    have := pow_le_pow_left₀ ht.le (show t ≤ σ*√Λ/M from min_le_right _ _) 2
    rwa [div_pow,mul_pow,Real.sq_sqrt hp'.le] at this
  have henergy : C*(1+t^2/σ^2) ≤ Λ := by
    have h' : t^2/σ^2 ≤ Λ/M^2 := by
      rw [div_le_iff₀ (by positivity)]
      exact ht2.trans_eq (by ring)
    rw [mul_add,mul_one]
    have h'' : C*(Λ/M^2) ≤ Λ/2 := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hMC hp'.le]
    linarith [mul_le_mul_of_nonneg_left h' hC]
  have hlin : t/10 ≤ gap (Real.exp (-(t^2/2))) := by
    apply linear
    have log2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at log2
    nlinarith
  have ht3 : 20*B*σ ≤ t := by
    apply le_min hsmall
    rw [le_div_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right hlarge hs.le]
  have h4 : min 1 (σ*√Λ) ≤ t*M := by
    rw [show t = min 1 (σ*√Λ/M) by rfl, min_mul_of_nonneg _ _ hp.le,
      one_mul, div_mul_cancel₀ _ hp.ne']
    exact min_le_min_right _ hM
  rw [div_le_iff₀ (by positivity)]
  have he : t ≤ 20 * e := by linarith [plane t ht ht1 henergy]
  nlinarith [mul_le_mul_of_nonneg_right he hp.le]

end Joint

end AreaAlgebra.DistanceBudget
