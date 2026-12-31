import AreaAlgebra.StressSeries
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First inverse-charge correction to the universal pulse cost

Sum the angular masses times their excess factors using a telescoping
rational function and the Basel sum. Bound the exact series on both
sides of its first-order asymptotic for every positive charge.
-/

open Filter Topology Real AreaAlgebra.StressSeries

namespace AreaAlgebra.ChargeExpansion
noncomputable section

def mean : ℝ := 241 - 24 * π^2
def moment (n : ℕ) := mass n * ratio (weight n)
def edge (x : ℝ) :=
  -152/(x-3) + 216/(x-2) - 216/(x-1) + 152/x +
    336/(x-3)^2 - 144/(x-2)^2 + 144/(x-1)^2 + 48/x^2
def boundary (n : ℕ) := edge (weight n)
def base (n : ℕ) := 288*(1/(2*((n:ℝ)+1))^2 - 1/(2*(n:ℝ)+1)^2)

theorem atFour : boundary 0 = 241 := by norm_num [boundary,edge,weight]

theorem splitEdge {x : ℝ} (hx : 4 ≤ x) :
    96*(2*x-1)/denominator x * ratio x =
    edge x - edge (x+2) + 288*(1/(x-2)^2 - 1/(x-3)^2) := by
  have h₀ : 0 < x := by linarith
  have h₁ : 0 < x-1 := by linarith
  have h₂ : 0 < x-2 := by linarith
  have h₃ : 0 < x-3 := by linarith
  rw [ratio, factored, eigen, edge, edge, show x+2-3 = x-1 by ring,
    show x+2-2 = x by ring, show x+2-1 = x+1 by ring]
  field_simp
  ring

theorem telescope (n : ℕ) : moment n = boundary n - boundary (n+1) + base n := by
  rw [moment, mass, splitEdge (weightBound n), boundary, boundary, base,
    show weight (n+1) = weight n+2 by unfold weight; push_cast; ring,
    show weight n-2 = 2*((n:ℝ)+1) by unfold weight; ring,
    show weight n-3 = 2*(n:ℝ)+1 by unfold weight; ring]

theorem even : HasSum (fun n : ℕ ↦ (1:ℝ) / (↑(2*n : ℕ):ℝ)^2) (π^2/24) := by
  convert hasSum_zeta_two.div_const 4 using 1
  · funext n
    push_cast
    rw [mul_pow]
    ring
  · ring

theorem odd : HasSum (fun n : ℕ ↦ (1:ℝ) / (↑(2*n+1 : ℕ):ℝ)^2) (π^2/8) := by
  let f := fun n : ℕ ↦ (1:ℝ)/(n:ℝ)^2
  have ht := hasSum_zeta_two.summable.comp_injective
    (i := fun n : ℕ ↦ 2*n+1) (by intro i j h; dsimp at h; omega)
  have he := HasSum.even_add_odd (f := f) even ht.hasSum
  have hh := he.unique hasSum_zeta_two
  convert ht.hasSum using 1
  · rfl
  linarith only [hh]

theorem alternating : HasSum base (-24*π^2) := by
  have hs := (hasSum_nat_add_iff' 1).2 even
  simp only [Finset.sum_range_one, mul_zero, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, div_zero, sub_zero] at hs
  convert (hs.sub odd).mul_left 288 using 1
  · funext n
    unfold base
    push_cast
    rfl
  · ring


theorem vanishes : Tendsto boundary atTop (𝓝 0) := by
  have hw : Tendsto weight atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro n
    change (n:ℝ) ≤ weight n
    unfold weight
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht (a : ℝ) : Tendsto (fun n ↦ weight n-a) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hw
  have hd (b a : ℝ) : Tendsto (fun n ↦ b/(weight n-a)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (ht a)
  have he (b a : ℝ) : Tendsto (fun n ↦ b/(weight n-a)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (ht a))
  have hl := (((((((hd (-152) 3).add (hd 216 2)).sub (hd 216 1)).add (hd 152 0)).add
    (he 336 3)).sub (he 144 2)).add (he 144 1)).add (he 48 0)
  change Tendsto (fun n ↦ edge (weight n)) atTop _
  simpa [edge] using hl

theorem momentPos (n : ℕ) : 0 < moment n :=
  mul_pos (massPos n) (ratioBounds (weightBound n)).1

theorem firstMoment : HasSum moment mean := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ (momentPos n).le)]
  simp_rw [telescope, Finset.sum_add_distrib, Finset.sum_range_sub', atFour]
  simpa [mean,sub_eq_add_neg, neg_mul] using
    (vanishes.const_sub 241).add alternating.tendsto_sum_nat

theorem meanPos : 0 < mean := by
  rw [← firstMoment.tsum_eq]
  exact firstMoment.summable.tsum_pos (fun i ↦ (momentPos i).le) 0 (momentPos 0)

def deficit (c : ℝ) (i : ℕ) := moment i / (c+ratio (weight i))

theorem errorSeries {c : ℝ} (hc : 0 < c) : HasSum (deficit c) (1-correction c) := by
  convert total.sub (series hc) using 1
  funext n
  unfold deficit moment term
  have hr := (ratioBounds (weightBound n)).1
  field_simp
  ring

theorem tangent {c a r : ℝ} (hc : 0 < c) (ha : 0 < a) (hr : 0 < r) :
    a/(c+a) + c/(c+a)^2*(r-a) - r/(c+r) =
    c*(r-a)^2/((c+a)^2*(c+r)) := by
  field_simp
  ring


theorem enclosure {c : ℝ} (hc : 0 < c) :
    mean/(c+22/5) ≤ 1 - correction c ∧ 1 - correction c ≤ mean/(c+mean) := by
  have ht := errorSeries hc
  have hs := firstMoment.div_const (c+22/5)
  have hu := (total.mul_left (mean/(c+mean))).add
    ((firstMoment.sub (total.mul_left mean)).mul_left (c/(c+mean)^2))
  rw [mul_one,mul_one,sub_self,mul_zero,add_zero] at hu
  constructor
  · rw [← hs.tsum_eq, ← ht.tsum_eq]
    refine hs.summable.tsum_le_tsum ?_ ht.summable
    intro n
    obtain ⟨hl,hr⟩ := ratioBounds (weightBound n)
    exact div_le_div_of_nonneg_left (momentPos n).le (by positivity)
      (add_le_add le_rfl hr)
  · rw [← ht.tsum_eq, ← hu.tsum_eq]
    refine ht.summable.tsum_le_tsum ?_ hu.summable
    intro n
    have hr := (ratioBounds (weightBound n)).1
    have ha := meanPos
    have hd := tangent hc ha hr
    have hb : 0 ≤ c*(ratio (weight n)-mean)^2/((c+mean)^2*(c+ratio (weight n))) :=
      by positivity
    rw [← hd] at hb
    unfold deficit moment
    rw [mul_div_assoc]
    linarith only [mul_nonneg (massPos n).le hb]

theorem secondOrder {c : ℝ} (hc : 0 < c) :
    0 ≤ correction c - (1-mean/c) ∧
    correction c - (1-mean/c) ≤ (22/5)*mean/(c*(c+22/5)) := by
  have ha := meanPos
  obtain ⟨hl,hu⟩ := enclosure hc
  have ht := div_le_div_of_nonneg_left ha.le hc (show c ≤ c+mean by linarith)
  refine ⟨by linarith, (show correction c - (1-mean/c) ≤ mean/c - mean/(c+22/5)
    by linarith).trans_eq ?_⟩
  field_simp
  ring

theorem limit : Tendsto (fun c ↦ c*(1-correction c)) atTop (𝓝 mean) := by
  have hs : Tendsto (fun c : ℝ ↦ (22/5)*mean/(c+22/5)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id)
  have he : Tendsto (fun c ↦ mean - c*(1-correction c)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hs
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with c hc
      have hh := (secondOrder hc).1
      rw [show mean - c*(1-correction c) = c*(correction c - (1-mean/c)) by
        field_simp; ring]
      exact mul_nonneg hc.le hh
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with c hc
      have hh := (enclosure hc).1
      rw [div_le_iff₀ (by positivity)] at hh
      rw [le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hh hc.le]
  simpa using he.const_sub mean

end
end AreaAlgebra.ChargeExpansion
