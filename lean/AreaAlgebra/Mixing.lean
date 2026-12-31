import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Semicontinuity.Defs

/-!
# Rare preparations and the response at an electric wave

All entropy changes and divergences below have been multiplied by the area
scale. The first limit is taken in the probability of sending a signal,
at fixed wave amplitude. The second limit is taken in the wave amplitude.

The analytic content starts with the balance law, the information inequality
and one-sided bounds. No operator-algebraic data processing theorem, entropy
prescription or field equation is inferred from real arithmetic alone.
-/

open Filter Topology

namespace AreaAlgebra.Mixing

/-- Every strictly smaller value is an eventual lower bound as the argument
approaches zero from above. This does not require the function to converge. -/
def Lower (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ p in 𝓝[>] (0 : ℝ), a - ε ≤ f p

/-- The complementary one-sided upper bound. -/
def Upper (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ p in 𝓝[>] (0 : ℝ), f p ≤ a + ε

theorem lower_of_tendsto {f : ℝ → ℝ} {a : ℝ} (h : Tendsto f (𝓝[>] 0) (𝓝 a)) :
    Lower f a :=
  fun _ hε ↦ h.eventually_const_le (sub_lt_self _ hε)

theorem upper_of_tendsto {f : ℝ → ℝ} {a : ℝ} (h : Tendsto f (𝓝[>] 0) (𝓝 a)) :
    Upper f a :=
  fun _ hε ↦ h.eventually_le_const (lt_add_of_pos_right _ hε)

/-- A finite-valued lower semicontinuous branch cost gives the required
bound along every mixture path converging to the reference state. -/
theorem lower_of_semicontinuous {X : Type*} [TopologicalSpace X]
    {state : ℝ → X} {vacuum : X} {cost : X → ℝ}
    (hs : Tendsto state (𝓝[>] 0) (𝓝 vacuum))
    (hc : LowerSemicontinuousAt cost vacuum) :
    Lower (fun p ↦ cost (state p)) (cost vacuum) := by
  intro ε hε
  exact (hs.eventually (hc _ (sub_lt_self _ hε))).mono fun _ h ↦ le_of_lt h

/-- Scalar data at one fixed amplitude. The three functions named `cost`
are relative entropies in area units for the conditional outputs against
the mixture, before multiplying by their probabilities. -/
structure Trial where
  deficit : ℝ
  branch : ℝ
  plus : ℝ
  minus : ℝ
  residual : ℝ
  tolerance : ℝ
  change : ℝ → ℝ
  gain : ℝ → ℝ
  remainder : ℝ → ℝ
  costVac : ℝ → ℝ
  costPlus : ℝ → ℝ
  costMinus : ℝ → ℝ

/-- Mean accessible cost of the two nonvacuum branches in the dilute limit. -/
noncomputable def Trial.signal (T : Trial) : ℝ := (T.plus + T.minus) / 2

/-- Input required at one amplitude. The lower bounds need not be tight.
The branch correction and the mixing correction may have either sign. -/
structure Trial.Admissible (T : Trial) : Prop where
  balance : ∀ᶠ p in 𝓝[>] (0 : ℝ),
    T.change p = p * (T.branch - T.deficit) + T.gain p + T.remainder p
  information : ∀ᶠ p in 𝓝[>] (0 : ℝ),
    (1 - p) * T.costVac p + p * (T.costPlus p + T.costMinus p) / 2 ≤ T.gain p
  vacuum : ∀ᶠ p in 𝓝[>] (0 : ℝ), 0 ≤ T.costVac p
  positiveBranch : Lower T.costPlus T.plus
  negativeBranch : Lower T.costMinus T.minus
  residualBound : Lower (fun p ↦ T.remainder p / p) T.residual
  equilibrium : Upper (fun p ↦ T.change p / p) T.tolerance

/-- First limit. The nonnegative vacuum contribution may be discarded, but
the cost of each nonvacuum branch survives division by the rare probability. -/
theorem rareMixture (T : Trial) (h : T.Admissible) :
    T.signal + T.branch + T.residual ≤ T.deficit + T.tolerance := by
  by_contra! hgap
  let ε := (T.signal + T.branch + T.residual - (T.deficit + T.tolerance)) / 4
  have hε : 0 < ε := div_pos (sub_pos.mpr hgap) (by norm_num)
  have hc : ∀ᶠ _p in 𝓝[>] (0 : ℝ), T.signal + T.branch + T.residual ≤
      T.deficit + T.tolerance + 3 * ε := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1), h.balance, h.information,
      h.vacuum, h.positiveBranch ε hε, h.negativeBranch ε hε, h.residualBound ε hε,
      h.equilibrium ε hε] with p hp hb hi hv hplus hminus hr he
    have h₀ := mul_nonneg (sub_nonneg.mpr hp.2.le) hv
    have h₁ := (le_div_iff₀ hp.1).mp hr
    have h₂ := (div_le_iff₀ hp.1).mp he
    have h₃ := mul_le_mul_of_nonneg_left (add_le_add hplus hminus) hp.1.le
    apply (mul_le_mul_iff_right₀ hp.1).mp
    unfold Trial.signal
    linarith only [h₀, h₁, h₂, h₃, hb, hi]
  obtain ⟨_, hbound⟩ := hc.exists
  dsimp [ε] at hbound
  linarith

/-- Second limit. No uniformity in the mixture probability across amplitudes
is used. Bounds on the two corrections enter separately and add with signs. -/
theorem quadraticLimit (T : ℝ → Trial) {S b m D δ : ℝ}
    (adm : ∀ᶠ a in 𝓝[>] (0 : ℝ), (T a).Admissible)
    (signal : Lower (fun a ↦ (T a).signal / a ^ 2) S)
    (branch : Lower (fun a ↦ (T a).branch / a ^ 2) b)
    (residual : Lower (fun a ↦ (T a).residual / a ^ 2) m)
    (area : Upper (fun a ↦ (T a).deficit / a ^ 2) D)
    (equilibrium : Upper (fun a ↦ (T a).tolerance / a ^ 2) δ) :
    S + b + m ≤ D + δ := by
  by_contra! hgap
  let ε := (S + b + m - (D + δ)) / 6
  have hε : 0 < ε := div_pos (sub_pos.mpr hgap) (by norm_num)
  have hc : ∀ᶠ _a in 𝓝[>] (0 : ℝ), S + b + m ≤ D + δ + 5 * ε := by
    filter_upwards [adm, signal ε hε, branch ε hε, residual ε hε,
      area ε hε, equilibrium ε hε] with a ha hs hb hm hd he
    have ht := div_le_div_of_nonneg_right (rareMixture (T a) ha) (sq_nonneg a)
    simp only [add_div] at ht
    linarith only [hs, hb, hm, hd, he, ht]
  obtain ⟨_, hbound⟩ := hc.exists
  dsimp [ε] at hbound
  linarith

/-- At an electric input the upper comparison is saturated. Differentiability
of the correction at that input fixes the mixed coefficient, even if the
correction changes sign elsewhere. -/
theorem saturatedSlope {R : ℝ → ℝ} {L C H : ℝ} (h₀ : 0 ≤ R 0)
    (hd : HasDerivAt R L 0)
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), R s ≤ 2 * C * s + H * s ^ 2) :
    R 0 = 0 ∧ 2 * C = L := by
  have hr : R 0 = 0 := le_antisymm (by simpa using h.self_of_nhds) h₀
  have hmin : IsLocalMin (fun s : ℝ ↦ 2 * C * s + H * s ^ 2 - R s) 0 := by
    filter_upwards [h] with s hs
    simpa [hr] using sub_nonneg.mpr hs
  have dq : HasDerivAt (fun s : ℝ ↦ 2 * C * s + H * s ^ 2) (2 * C) 0 := by
    simpa [Pi.add_def] using (((hasDerivAt_id' (0 : ℝ)).const_mul (2 * C)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul H))
  exact ⟨hr, sub_eq_zero.mp (hmin.hasDerivAt_eq_zero (dq.sub hd))⟩

/-- End-to-end implication with control of the *combined* correction.
The first index labels the signed admixture, the second the total amplitude.
Geometric and microscopic inputs only enter through their respective
one-sided envelopes. They need no shared convergence rate. -/
theorem slopeFromTrials (T : ℝ → ℝ → Trial) {R : ℝ → ℝ} {L C H : ℝ}
    (adm : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), (T s a).Admissible)
    (microscopic : ∀ᶠ s in 𝓝 (0 : ℝ), Lower (fun a ↦
      ((T s a).branch + (T s a).residual - (T s a).tolerance) / a ^ 2) (R s))
    (geometric : ∀ᶠ s in 𝓝 (0 : ℝ), Upper (fun a ↦
      ((T s a).deficit - (T s a).signal) / a ^ 2) (2 * C * s + H * s ^ 2))
    (h₀ : 0 ≤ R 0) (hd : HasDerivAt R L 0) :
    R 0 = 0 ∧ 2 * C = L := by
  apply saturatedSlope (H := H) h₀ hd
  filter_upwards [adm, microscopic, geometric] with s htrial hlow hhigh
  by_contra! hgap
  let ε := (R s - (2 * C * s + H * s ^ 2)) / 3
  have hε : 0 < ε := div_pos (sub_pos.mpr hgap) (by norm_num)
  obtain ⟨a, ha, hl, hu⟩ := (htrial.and ((hlow ε hε).and (hhigh ε hε))).exists
  have hcmp : (T s a).branch + (T s a).residual - (T s a).tolerance ≤
      (T s a).deficit - (T s a).signal := by
    linarith only [rareMixture (T s a) ha]
  have hbound := hl.trans ((div_le_div_of_nonneg_right hcmp (sq_nonneg a)).trans hu)
  dsimp [ε] at hbound
  linarith

/-- Finite tests on two signs. Here `L` is a comparison slope supplied at
the two tests. No differentiability or continuum of tests is required. -/
theorem twoSigns {C L H δ s : ℝ} (hs : 0 < s)
    (hp : L * s - δ ≤ 2 * C * s + H * s ^ 2)
    (hm : L * (-s) - δ ≤ 2 * C * (-s) + H * (-s) ^ 2) :
    |2 * C - L| ≤ δ / s + s * H := by
  apply (mul_le_mul_iff_left₀ hs).mp
  conv_lhs => rw [← abs_of_pos hs, ← abs_mul]
  rw [add_mul, div_mul_cancel₀ _ hs.ne', abs_le]
  constructor <;> linarith

/-- The finite bound separates errors inversely proportional to probe strength
from the quadratic contribution. Its exact minimum occurs at `√(δ / H)`. -/
theorem optimalProbe {δ H : ℝ} (hδ : 0 < δ) (hH : 0 < H) :
    0 < Real.sqrt (δ / H) ∧
      δ / Real.sqrt (δ / H) + Real.sqrt (δ / H) * H = 2 * Real.sqrt (δ * H) ∧
      ∀ s : ℝ, 0 < s → 2 * Real.sqrt (δ * H) ≤ δ / s + s * H := by
  have hr := Real.sqrt_pos.mpr (div_pos hδ hH)
  have hsq : Real.sqrt (δ / H) ^ 2 * H = δ := by
    rw [Real.sq_sqrt (div_pos hδ hH).le, div_mul_cancel₀ _ hH.ne']
  have hprod : Real.sqrt (δ / H) * H = Real.sqrt (δ * H) := by
    rw [← Real.sqrt_sq (mul_pos hr hH).le, mul_pow, pow_two H, ← mul_assoc, hsq]
  refine ⟨hr, ?_, ?_⟩
  · rw [← hprod]
    apply (mul_left_inj' hr.ne').mp
    rw [add_mul, div_mul_cancel₀ _ hr.ne']
    linarith only [hsq]
  · intro s hs
    apply (mul_le_mul_iff_left₀ hs).mp
    rw [add_mul, div_mul_cancel₀ _ hs.ne', ← hprod]
    linarith only [hsq, mul_nonneg hH.le (sq_nonneg (s - Real.sqrt (δ / H)))]

/-- Sharpness even with all real test amplitudes. The global two-sided
comparison is equivalent to the optimal uncertainty interval. -/
theorem allSigns_iff {C L H δ : ℝ} (hH : 0 < H) (hδ : 0 ≤ δ) :
    (∀ s : ℝ, L * s - δ ≤ 2 * C * s + H * s ^ 2) ↔
      |2 * C - L| ≤ 2 * Real.sqrt (δ * H) := by
  have hsq := Real.sq_sqrt (mul_nonneg hδ hH.le)
  constructor
  · intro h
    have ht := h ((L - 2 * C) / (2 * H))
    field_simp at ht
    have hs : (2 * C - L) ^ 2 ≤ (2 * Real.sqrt (δ * H)) ^ 2 := by
      linarith only [ht, hsq]
    simpa only [Real.sqrt_sq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (Real.sqrt_nonneg (δ * H)))] using Real.abs_le_sqrt hs
  · intro h s
    have hb := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
    apply (mul_le_mul_iff_right₀ hH).mp
    linarith only [hb, hsq, sq_nonneg (2 * H * s + (2 * C - L))]

end AreaAlgebra.Mixing
