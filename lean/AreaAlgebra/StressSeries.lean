import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The finite central charge correction

In the radial calculation n labels conformal weight 4+2n. We derive the
norm ratio from the block coefficients, sum the angular masses by an
exact tail identity and control the infinite series for every c > 0.
The Virasoro and Hankel representations are proved in the manuscript.
-/

open Filter Topology Real

namespace AreaAlgebra.StressSeries
noncomputable section

def weight (n : ℕ) : ℝ := 4 + 2*(n:ℝ)
def eigen (h : ℝ) : ℝ := h*(h-1)
def denominator (h : ℝ) : ℝ := eigen h * (eigen h-2)*(eigen h-6)
def ratio (h : ℝ) : ℝ := 288*(eigen h - 1)/denominator h
def mass (n : ℕ) : ℝ := 96*(2*weight n-1)/denominator (weight n)
def tail (n : ℕ) : ℝ :=
  24/((weight n-3)*(weight n-2)*(weight n-1)*weight n)
def term (c : ℝ) (n : ℕ) : ℝ := mass n * (c/(c+ratio (weight n)))
def correction (c : ℝ) : ℝ := ∑' n, term c n

theorem factored (h : ℝ) :
    denominator h = (h-3)*(h-2)*(h-1)*h*(h+1)*(h+2) := by
  unfold denominator eigen
  ring

theorem eigenBound {h : ℝ} (hh : 4 ≤ h) : 12 ≤ eigen h := by
  unfold eigen
  nlinarith only [hh]

theorem positive {h : ℝ} (hh : 4 ≤ h) : 0 < denominator h := by
  have he := eigenBound hh
  unfold denominator
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

/-- The relative excess of the exact norm over its disconnected part. -/
theorem normRatio {c h a : ℝ} (hc : 0 < c) (hh : 4 ≤ h) (ha : 0 < a) :
    (a*denominator h/36 + 8/c*(eigen h-1)*a) / (a*denominator h/36) =
      1+ratio h/c := by
  have hd := positive hh
  unfold ratio
  field_simp
  ring

theorem ratioBounds {h : ℝ} (hh : 4 ≤ h) : 0 < ratio h ∧ ratio h ≤ 22/5 := by
  have hd := positive hh
  have he := eigenBound hh
  rw [ratio, div_le_iff₀ hd]
  refine ⟨div_pos (by linarith) hd, ?_⟩
  have hf : 0 ≤ (eigen h - 12) * (22*(eigen h)^2+88*eigen h-120) := by
    exact mul_nonneg (by linarith) (by nlinarith only [he])
  unfold denominator
  linarith only [hf]

theorem weightBound (n : ℕ) : 4 ≤ weight n := by
  unfold weight
  simp

theorem massPos (n : ℕ) : 0 < mass n := by
  have hh := weightBound n
  exact div_pos (by linarith) (positive hh)

theorem angularMass {h : ℝ} (hh : 4 ≤ h) :
    6*(4/(h*(h+1)*(h+2)))^2 /
        (((h-3)*(h-2)*(h-1))/((2*h-1)*h*(h+1)*(h+2))) =
      96*(2*h-1)/denominator h := by
  have h₀ : 0 < h := by linarith
  have h₁ : 0 < h-1 := by linarith
  have h₂ : 0 < h-2 := by linarith
  have h₃ : 0 < h-3 := by linarith
  have h₄ : 0 < 2*h-1 := by linarith
  rw [factored]
  field_simp
  ring

theorem difference (n : ℕ) : mass n = tail n - tail (n+1) := by
  have hh := weightBound n
  have h₀ : 0 < weight n := by linarith
  have h₁ : 0 < weight n-1 := by linarith
  have h₂ : 0 < weight n-2 := by linarith
  have h₃ : 0 < weight n-3 := by linarith
  have hw : weight (n+1) = weight n+2 := by unfold weight; push_cast; ring
  rw [mass, factored, tail, tail, hw, show weight n+2-3 = weight n-1 by ring,
      show weight n+2-2 = weight n by ring, show weight n+2-1 = weight n+1 by ring]
  field_simp
  ring

theorem first : mass 0 = 14/15 ∧ ratio (weight 0) = 22/5 ∧ tail 0 = 1 := by
  norm_num [mass, ratio, tail, weight, denominator, eigen]

theorem finiteMass (N : ℕ) : ∑ i ∈ Finset.range N, mass i = 1-tail N := by
  simp_rw [difference]
  rw [Finset.sum_range_sub', first.2.2]

theorem tailLimit : Tendsto tail atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ ↦ (weight n-3)*(weight n-2)*(weight n-1)*weight n)
      atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro n
    change (n:ℝ) ≤ (weight n-3)*(weight n-2)*(weight n-1)*weight n
    have hh := weightBound n
    have ha : 1 ≤ (weight n-3)*(weight n-2)*(weight n-1) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)) (by linarith)
    exact le_trans (show (n:ℝ) ≤ weight n by unfold weight; linarith [Nat.cast_nonneg (α := ℝ) n])
      (le_mul_of_one_le_left (by linarith) ha)
  exact tendsto_const_nhds.div_atTop ht

theorem total : HasSum mass 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ (massPos n).le)]
  simp_rw [finiteMass]
  simpa using tailLimit.const_sub 1

theorem termBounds {c : ℝ} (hc : 0 < c) (n : ℕ) :
    c/(c+22/5)*mass n ≤ term c n ∧ term c n < mass n := by
  obtain ⟨hl,hu⟩ := ratioBounds (weightBound n)
  rw [term, mul_comm _ (mass n)]
  exact ⟨mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hc.le (by positivity)
    (by linarith)) (massPos n).le, mul_lt_of_lt_one_right (massPos n)
      ((div_lt_one (by positivity)).mpr (by linarith))⟩

theorem series {c : ℝ} (hc : 0 < c) : HasSum (term c) (correction c) := by
  have hn (n : ℕ) : 0 ≤ term c n :=
    (mul_nonneg (by positivity) (massPos n).le).trans (termBounds hc n).1
  exact (Summable.of_nonneg_of_le hn (fun i ↦ (termBounds hc i).2.le)
    total.summable).hasSum

theorem bounds {c : ℝ} (hc : 0 < c) :
    c/(c+22/5) ≤ correction c ∧ correction c < 1 := by
  have lower := (total.mul_left (c/(c+22/5))).summable.tsum_le_tsum
    (fun n ↦ (termBounds hc n).1) (series hc).summable
  rw [(total.mul_left _).tsum_eq, mul_one, (series hc).tsum_eq] at lower
  have upper := (series hc).summable.tsum_lt_tsum (fun n ↦ (termBounds hc n).2.le)
    (termBounds hc 0).2 total.summable
  rw [(series hc).tsum_eq, total.tsum_eq] at upper
  exact ⟨lower, upper⟩

theorem remainder {c : ℝ} (hc : 0 < c) :
    0 < 1 - correction c ∧ 1 - correction c ≤ 22/(5*c+22) := by
  obtain ⟨hl,hu⟩ := bounds hc
  refine ⟨by linarith, (sub_le_sub_left hl 1).trans_eq ?_⟩
  field_simp
  ring

theorem largeCharge : Tendsto correction atTop (𝓝 1) := by
  have hu : Tendsto (fun c : ℝ ↦ 22/(5*c+22)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ ?_)
    exact tendsto_id.const_mul_atTop (by norm_num)
  have he : Tendsto (fun c ↦ 1-correction c) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hu
    · exact (eventually_gt_atTop 0).mono fun _ hc ↦ (remainder hc).1.le
    · exact (eventually_gt_atTop 0).mono fun _ hc ↦ (remainder hc).2
  simpa using he.const_sub 1

theorem ratioDecreases {u v : ℝ} (hu : 4 ≤ u) (hv : u ≤ v) :
    ratio v ≤ ratio u := by
  have he := eigenBound hu
  have hle : eigen u ≤ eigen v := by
    unfold eigen
    exact mul_le_mul hv (by linarith) (by linarith) (by linarith)
  have heq (h : ℝ) (hh : 12 ≤ eigen h) :
      ratio h = 144*(1/eigen h + 1/(eigen h-2))/(eigen h-6) := by
    have h₁ : 0 < eigen h := by linarith
    have h₂ : 0 < eigen h-2 := by linarith
    have h₃ : 0 < eigen h-6 := by linarith
    unfold ratio denominator
    field_simp
    ring
  rw [heq u he, heq v (he.trans hle)]
  have h₀ : 0 < eigen u := by linarith
  have h₁ : 0 < eigen u-2 := by linarith
  have h₂ : 0 < eigen u-6 := by linarith
  have h₃ : 0 < eigen v := by linarith
  have h₄ : 0 < eigen v-2 := by linarith
  gcongr

/-- A computable enclosure using exactly the first N terms. -/
theorem enclosure {c : ℝ} (hc : 0 < c) (N : ℕ) :
    (∑ i ∈ Finset.range N, term c i) + tail N*(c/(c+ratio (weight N))) ≤ correction c ∧
    correction c ≤ (∑ i ∈ Finset.range N, term c i) + tail N := by
  have ht := (series hc).summable.sum_add_tsum_nat_add N
  rw [(series hc).tsum_eq] at ht
  have ha := total.summable.sum_add_tsum_nat_add N
  rw [total.tsum_eq, finiteMass] at ha
  have hb : ∑' i, mass (i+N) = tail N := by linarith
  have hm := (summable_nat_add_iff N).mpr total.summable
  have hs := (summable_nat_add_iff N).mpr (series hc).summable
  rw [← ht, ← hb, ← tsum_mul_right]
  refine ⟨add_le_add le_rfl ((hm.mul_right _).tsum_le_tsum ?_ hs),
    add_le_add le_rfl (hs.tsum_le_tsum (fun i ↦ (termBounds hc (i+N)).2.le) hm)⟩
  intro i
  have hr := (ratioBounds (weightBound (i+N))).1
  have hl := ratioDecreases (weightBound N)
    (show weight N ≤ weight (i+N) by
      unfold weight
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) i])
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hc.le
    (by positivity) (add_le_add le_rfl hl)) (massPos _).le

/-- A single angular component after the Hankel norm identity.
The joint factor 1/8 includes the two Wick contractions. -/
theorem oneChannel (n : ℕ) (c W : ℝ) :
    (1/8:ℝ) * (4*π/3*mass n)*W*(c/(c+ratio (weight n))) = π/6*W*term c n := by
  unfold term
  ring

theorem bothChannels {c : ℝ} (hc : 0 < c) (W : ℝ) :
    HasSum (fun n ↦ 2*((1/8:ℝ)*(4*π/3*mass n)*W*(c/(c+ratio (weight n)))))
      (π/3*W*correction c) := by
  have ht := (series hc).mul_left (π/3*W)
  convert ht using 1
  funext n
  rw [oneChannel]
  ring

theorem additiveLimit (W : ℝ) :
    Tendsto (fun c : ℝ ↦ π/3*(c+correction c)*W - π/3*c*W) atTop (𝓝 (π/3*W)) := by
  have he (c : ℝ) : π/3*(c+correction c)*W - π/3*c*W = π/3*W*correction c := by ring
  simp_rw [he]
  simpa using largeCharge.const_mul (π/3*W)

end
end AreaAlgebra.StressSeries
