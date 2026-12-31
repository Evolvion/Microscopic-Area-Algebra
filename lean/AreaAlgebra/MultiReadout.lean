import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Resolving both complete sector labels

Write each compressed joint effect as a sum of rank-one effects.
The Gram bound is for complex unit-ball vectors, including a zero test
for a label outside the selected set. The displacement estimates and
the large-number Laguerre asymptotics are inputs from Appendix I.
-/

open Filter Topology
open scoped InnerProductSpace

namespace AreaAlgebra.MultiReadout

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The diagonal deficits absorb the cross term when the two by two
Gram determinant of the complement is nonnegative. -/
theorem synthesis (a b : ℂ) (u v : E)
    (hu : ‖u‖^2 ≤ 1) (hv : ‖v‖^2 ≤ 1)
    (hov : ‖⟪u,v⟫_ℂ‖^2 ≤ (1-‖u‖^2)*(1-‖v‖^2)) :
    ‖a • u + b • v‖^2 ≤ ‖a‖^2+‖b‖^2 := by
  have hc := RCLike.re_le_norm (⟪a • u,b • v⟫_ℂ)
  rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj] at hc
  let A := ‖a‖^2*(1-‖u‖^2)
  let B := ‖b‖^2*(1-‖v‖^2)
  have ha : 0 ≤ A := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu)
  have hb : 0 ≤ B := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hv)
  have hs : (‖a‖*(‖b‖*‖⟪u,v⟫_ℂ‖))^2 ≤ A*B := by
    unfold A B
    linarith only [mul_le_mul_of_nonneg_left hov (sq_nonneg (‖a‖ * ‖b‖))]
  have hl : 2*(‖a‖*(‖b‖*‖⟪u,v⟫_ℂ‖)) ≤ A+B := by
    apply le_of_sq_le_sq _ (add_nonneg ha hb)
    linarith only [hs, sq_nonneg (A-B)]
  unfold A B at hl
  rw [@norm_add_sq ℂ, inner_smul_left, inner_smul_right, norm_smul, norm_smul]
  linarith only [hc,hl]

theorem gram (u v x : E)
    (hu : ‖u‖^2 ≤ 1) (hv : ‖v‖^2 ≤ 1)
    (hov : ‖⟪u,v⟫_ℂ‖^2 ≤ (1-‖u‖^2)*(1-‖v‖^2)) :
    ‖⟪u,x⟫_ℂ‖^2 + ‖⟪v,x⟫_ℂ‖^2 ≤ ‖x‖^2 := by
  let z := ⟪u,x⟫_ℂ • u + ⟪v,x⟫_ℂ • v
  let t := ‖⟪u,x⟫_ℂ‖^2 + ‖⟪v,x⟫_ℂ‖^2
  have h : RCLike.re ⟪x,z⟫_ℂ = t := by
    unfold z t
    rw [inner_add_right, inner_smul_right, inner_smul_right, map_add,
      inner_mul_symm_re_eq_norm, inner_mul_symm_re_eq_norm, norm_mul, norm_mul,
      norm_inner_symm x u, norm_inner_symm x v, sq, sq]
  have h₁ : t ≤ ‖x‖ * ‖z‖ := h.symm.trans_le (re_inner_le_norm _ _)
  have h₂ : ‖z‖^2 ≤ t := synthesis _ _ _ _ hu hv hov
  have ht : 0 ≤ t := by unfold t; positivity
  change t ≤ _
  rcases ht.eq_or_lt with he|hp
  · rw [← he]; positivity
  refine le_of_mul_le_mul_left ?_ hp
  linarith only [pow_le_pow_left₀ ht h₁ 2, mul_le_mul_of_nonneg_left h₂ (sq_nonneg ‖x‖)]

/-- Use a separate majorant for every row of the amplitude matrix.
The squared overlap p is symmetric in the two number indices. -/
theorem weights (r s p : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hp : p ≤ r^2) (hq : p ≤ s^2) :
    (1/(1+r))*(1/(1+s))*p ≤ (1-1/(1+r))*(1-1/(1+s)) := by
  have h : p ≤ r*s := by
    rcases le_total r s with h|h
    · nlinarith
    · nlinarith
  field_simp
  linarith

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

/-- Parseval normalization of the whole joint measurement fixes the
total trace, independently of the number of outcomes. -/
theorem totalTrace (b : OrthonormalBasis ν ℂ E) (g : ι → ι → κ → E)
    (hn : ∀ x : E, ∑ i, ∑ j, ∑ k, ‖⟪x,g i j k⟫_ℂ‖^2 = ‖x‖^2) :
    ∑ i, ∑ j, ∑ k, ‖g i j k‖^2 = (Fintype.card ν : ℝ) := by
  conv_lhs =>
    enter [2, i, 2, j, 2, k]
    rw [← b.sum_sq_norm_inner_right]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset κ)) (t := (Finset.univ : Finset ν)),
    Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset ν))]
  simp [hn, b.orthonormal.norm_eq_one]

/-- The two families include the square roots of the weights. Zero
vectors outside the selected labels account for unused outcomes. -/
theorem witness (s : Finset ι) (u v : ι → E) (g : ι → ι → κ → E)
    (R e : ℝ) (w h t : ι → ℝ)
    (hu : ∀ i, ‖u i‖^2 ≤ 1) (hv : ∀ j, ‖v j‖^2 ≤ 1)
    (hov : ∀ i j, ‖⟪u i,v j⟫_ℂ‖^2 ≤ (1-‖u i‖^2)*(1-‖v j‖^2))
    (ht : ∑ i, ∑ j, ∑ k, ‖g i j k‖^2 = R)
    (ha : ∀ i ∈ s, w i*(1-e) ≤ ∑ j, ∑ k, ‖⟪u i,g i j k⟫_ℂ‖^2)
    (hb : ∀ j ∈ s, w j*(h j^2-e*t j) ≤ ∑ i, ∑ k, ‖⟪v j,g i j k⟫_ℂ‖^2) :
    ∑ i ∈ s, w i*(1+h i^2-e*(1+t i)) ≤ R := by
  have h₁ : ∑ i ∈ s, w i*(1-e) ≤ ∑ i, ∑ j, ∑ k, ‖⟪u i,g i j k⟫_ℂ‖^2 :=
    (Finset.sum_le_sum ha).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (by intros; positivity))
  have h₂ : ∑ j ∈ s, w j*(h j^2-e*t j) ≤ ∑ j, ∑ i, ∑ k, ‖⟪v j,g i j k⟫_ℂ‖^2 :=
    (Finset.sum_le_sum hb).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (by intros; positivity))
  rw [Finset.sum_comm] at h₂
  have h₃ : (∑ i, ∑ j, ∑ k, (‖⟪u i,g i j k⟫_ℂ‖^2 + ‖⟪v j,g i j k⟫_ℂ‖^2)) ≤
      ∑ i, ∑ j, ∑ k, ‖g i j k‖^2 :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
      gram _ _ _ (hu i) (hv j) (hov i j)
  simp only [Finset.sum_add_distrib, ht] at h₃
  refine le_trans ?_ ((add_le_add h₁ h₂).trans h₃)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ le_of_eq (by ring)

/-- Bernoulli's bound and the truncated first moment control the loss in
the rotation amplitude. -/
theorem rotation (s : Finset ℕ) (p : ℕ → ℝ) (c d : ℝ)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hp : ∀ k ∈ s, 0 ≤ p k)
    (hm : ∑ k ∈ s, (k:ℝ)*p k ≤ d) :
    (∑ k ∈ s, p k) - (∑ k ∈ s, c^k*p k) ≤ d*(1-c) := by
  rw [← Finset.sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hc'))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ c-1 by linarith) k
  rw [show 1+(c-1) = c by ring] at h
  linarith only [mul_le_mul_of_nonneg_right h (hp k hk)]

theorem affine {α : Type*} (s : Finset α) (R c e : ℝ) (w h t d : α → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ht : ∀ i ∈ s, 0 ≤ t i)
    (hd : ∀ i ∈ s, t i - h i ≤ d i*(1-c))
    (hn : 0 < ∑ i ∈ s, w i*(1+t i))
    (hs : ∑ i ∈ s, w i*(1+h i^2-e*(1+t i)) ≤ R) :
    ((∑ i ∈ s, w i*(1+t i^2))-R)/(∑ i ∈ s, w i*(1+t i)) -
      (∑ i ∈ s, 2*w i*t i*d i)/(∑ i ∈ s, w i*(1+t i))*(1-c) ≤ e := by
  have hsum : ∑ i ∈ s, (w i*(1+t i^2) - 2*w i*t i*d i*(1-c) - e*(w i*(1+t i))) ≤ R := by
    refine le_trans (Finset.sum_le_sum ?_) hs
    intro i hi
    have hsq : t i^2-2*t i*d i*(1-c) ≤ h i^2 := by
      linarith only [mul_le_mul_of_nonneg_left (hd i hi) (ht i hi),sq_nonneg (t i-h i)]
    linarith only [mul_le_mul_of_nonneg_left hsq (hw i hi)]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  rw [div_mul_eq_mul_div, ← sub_div, div_le_iff₀ hn]
  linarith only [hsum]

/-- A single coordinate error never exceeds total variation. -/
theorem coordinate (p q : ι → ℝ) (i : ι) (hp : ∑ j, p j = 1) (hq : ∑ j, q j = 1) :
    |p i - q i| ≤ (∑ j, |p j - q j|)/2 := by
  classical
  have h : ∑ j ∈ Finset.univ.erase i, (p j - q j) = -(p i - q i) := by
    have hh := Finset.sum_erase_add _ (fun j ↦ p j-q j) (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib (s := Finset.univ), hp, hq] at hh
    linarith
  have he := Finset.abs_sum_le_sum_abs (fun j ↦ p j-q j) (Finset.univ.erase i)
  rw [h, abs_neg] at he
  linarith only [he,Finset.sum_erase_add _ (fun j ↦ |p j-q j|) (Finset.mem_univ i)]

/-- The fair choice of which cut to measure mixes each target law
with the uniform distribution. -/
theorem randomChoice [Nonempty ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) :
    (∑ i, |p i - (p i + 1/(Fintype.card ι:ℝ))/2|)/2 ≤ (1-1/(Fintype.card ι:ℝ))/2 := by
  let m := (Fintype.card ι:ℝ)
  have hm : 1 ≤ m := by
    change (1:ℝ) ≤ (Fintype.card ι:ℝ)
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := ι))
  have hm0 : 0 < m := by linarith
  have hu : 0 ≤ 1/m := by positivity
  have hv : 1/m ≤ 1 := (div_le_iff₀ hm0).mpr (by linarith)
  have he : ∀ i, |p i - (p i + 1/m)/2| ≤ ((1-1/m)*p i + 1/m*(1-p i))/2 := by
    intro i
    have hi : p i ≤ 1 := (Finset.single_le_sum (fun j _ ↦ hp j)
      (Finset.mem_univ i)).trans_eq hs
    rw [abs_le]
    constructor <;> linarith only [mul_nonneg (sub_nonneg.mpr hv) (hp i),
      mul_nonneg hu (sub_nonneg.mpr hi)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (Finset.sum_le_sum fun i _ ↦ he i).trans ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_sub_distrib, hs, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ]
  change ((1-1/m)*1 + 1/m*(m*1-1))/2 ≤ 1-1/m
  field_simp
  linarith

/-- The intercept tends to one half from the three averaged weights. -/
theorem intercept (u v z : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 1))
    (hv : Tendsto v atTop (𝓝 1)) (hz : Tendsto z atTop (𝓝 1)) :
    Tendsto (fun R ↦ (u R+z R-1)/(u R+v R)) atTop (𝓝 (1/2)) := by
  have h := ((hu.add hz).sub_const 1).div (hu.add hv) (by norm_num)
  norm_num at h
  exact h

/-- The cap R is chosen before imposing a small shift. The filter
may be the joint limit in the number of labels and the nonzero shift. -/
theorem jointLimit {α : Type*} {l : Filter α} (e c : α → ℝ) (a b : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝 (1/2))) (hc : Tendsto c l (𝓝 1))
    (hl : ∀ᶠ R in atTop, ∀ᶠ i in l, a R - b R*(1-c i) ≤ e i)
    (hu : ∀ᶠ i in l, e i ≤ 1/2) : Tendsto e l (𝓝 (1/2)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨R,hR,hr⟩ := (hl.and (ha.eventually_const_lt hx)).exists
    have h := (tendsto_const_nhds (x := a R)).sub ((hc.const_sub 1).const_mul (b R))
    rw [sub_self, mul_zero, sub_zero] at h
    filter_upwards [h.eventually_const_lt hr, hR] with i hi he
    exact hi.trans_le he
  · intro x hx
    filter_upwards [hu] with i hi
    exact hi.trans_lt hx

/-- Consequences of the outward-rounded rows of the table. The first
three cases are also checked directly in SectorBounds. -/
theorem finiteExamples (e c : ℝ) :
    (0.9999 ≤ c → 0.1476409-3.802*(1-c) ≤ e → 0.14726 < e) ∧
    (0.9999 ≤ c → 0.1561141-4.231*(1-c) ≤ e → 0.15569 < e) ∧
    (0.9999 ≤ c → 0.1634799-4.662*(1-c) ≤ e → 0.16301 < e) ∧
    (0.99999 ≤ c → 0.3542236-158.299*(1-c) ≤ e → 0.35264 < e) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> linarith

/-- Average the retained probability over the whole initial segment.
The cutoff K may discard a vanishing fraction of the highest levels.
The function d bounds the probability tail below K. -/
theorem retained (t : ℕ → ℕ → ℝ) (K : ℕ → ℕ) (d : ℕ → ℝ)
    (ht : ∀ R j, j < R → t R j ∈ Set.Icc (0:ℝ) 1)
    (hk : Tendsto (fun R : ℕ ↦ (R:ℝ)⁻¹*(K R:ℝ)) atTop (𝓝 1)) (hd : Tendsto d atTop (𝓝 0))
    (h : ∀ᶠ R in atTop, K R ≤ R ∧ ∀ j < K R, 1-d R ≤ t R j) :
    Tendsto (fun R : ℕ ↦ (R:ℝ)⁻¹ * ∑ j ∈ Finset.range R, t R j) atTop (𝓝 1) := by
  have hlo := hk.mul (hd.const_sub 1)
  rw [sub_zero, one_mul] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [h] with R hR
    have low : (K R:ℝ)*(1-d R) ≤ ∑ j ∈ Finset.range R, t R j := by
      have hb := Finset.sum_le_sum (s := Finset.range (K R))
        (fun j hj ↦ hR.2 j (Finset.mem_range.mp hj))
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range] at hb
      exact hb.trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hR.1) fun j hj _ ↦ (ht R j (Finset.mem_range.mp hj)).1)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left low (by positivity)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with R hR
    have hb := Finset.sum_le_sum (s := Finset.range R)
      (fun j hj ↦ (ht R j (Finset.mem_range.mp hj)).2)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, mul_one] at hb
    exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (R:ℝ)⁻¹)).trans_eq
      (inv_mul_cancel₀ (by positivity))

/-- The two weighted averages have the same limit. This uses only
the mean retained probability, even when individual tails are large. -/
theorem weightedAverages (r : ℕ → ℝ) (t : ℕ → ℕ → ℝ) (hr : ∀ j, 0 ≤ r j)
    (hl : Tendsto r atTop (𝓝 0)) (ht : ∀ R j, j < R → t R j ∈ Set.Icc (0:ℝ) 1)
    (hm : Tendsto (fun R : ℕ ↦ (R:ℝ)⁻¹ * ∑ j ∈ Finset.range R, t R j) atTop (𝓝 1)) :
    ∀ q : ℕ, q ≤ 2 → Tendsto (fun R : ℕ ↦ (R:ℝ)⁻¹ *
      ∑ j ∈ Finset.range R, (1/(1+r j))*t R j^q) atTop (𝓝 1) := by
  intro q hq
  let w := fun j ↦ 1/(1+r j)
  have hw : Tendsto w atTop (𝓝 1) := by
    have hc := (tendsto_const_nhds (x := (1:ℝ))).div (hl.const_add 1) (by norm_num)
    rw [add_zero, div_one] at hc
    exact hc
  have hlo := hw.cesaro.sub ((hm.const_sub 1).const_mul 2)
  rw [sub_self, mul_zero, sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hw.cesaro ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with R hR
    have he : ∑ j ∈ Finset.range R, (w j - 2*(1-t R j)) ≤
        ∑ j ∈ Finset.range R, w j*t R j^q := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      obtain ⟨ha,hb⟩ := ht R j (Finset.mem_range.mp hj)
      have hw0 : 0 ≤ w j := by unfold w; have := hr j; positivity
      have hw1 : w j ≤ 1 := (div_le_iff₀ (by linarith [hr j])).mpr (by linarith [hr j])
      have hq' := pow_le_pow_of_le_one ha hb hq
      have htl : 2*t R j-1 ≤ t R j^q := by linarith [sq_nonneg (t R j-1)]
      linarith only [mul_le_mul_of_nonneg_left htl hw0,
        mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr hb)]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, Finset.card_range, mul_one] at he
    have hn : (R:ℝ)⁻¹ * R = 1 := inv_mul_cancel₀ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (R:ℝ)⁻¹), hn]
  · filter_upwards with R
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.sum_le_sum fun j hj ↦ ?_
    obtain ⟨ha,hb⟩ := ht R j (Finset.mem_range.mp hj)
    have hw0 : 0 ≤ w j := by unfold w; have := hr j; positivity
    exact mul_le_of_le_one_right hw0 (pow_le_one₀ ha hb)

/-- The first moment in the affine slope only needs the R levels
retained by the compression. Both tests use these same probabilities. -/
theorem truncated (R : ℕ) (p : ℕ → ℕ → ℝ) (w : ℕ → ℝ) (e c : ℝ)
    (hc : 0 ≤ c) (hu : c ≤ 1)
    (hp : ∀ i j, 0 ≤ p i j) (hw : ∀ j ∈ Finset.range R, 0 ≤ w j) :
    let t := fun j ↦ ∑ k ∈ Finset.range R, p k j
    let h := fun j ↦ ∑ k ∈ Finset.range R, c^k*p k j
    let d := fun j ↦ ∑ k ∈ Finset.range R, (k:ℝ)*p k j
    let D := ∑ j ∈ Finset.range R, w j*(1+t j)
    0 < D →
    (∑ j ∈ Finset.range R, w j*(1+h j^2-e*(1+t j))) ≤ (R:ℝ) →
    ((∑ j ∈ Finset.range R, w j*(1+t j^2))-R)/D -
      (∑ j ∈ Finset.range R, 2*w j*t j*d j)/D*(1-c) ≤ e := by
  intro t h d D hd hs
  exact affine _ _ _ _ w h t d hw (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ hp k i)
    (fun j _ ↦ rotation _ (fun k ↦ p k j) c (d j) hc hu (fun k _ ↦ hp k j) le_rfl) hd hs

end AreaAlgebra.MultiReadout
