import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp cost of two orders of calibration

q is the first energy vector, p the representing vector for minus the second
derivative divided by two. The local energy bound, density of
dilatable bounded readouts, physical target and separation of the two
response directions are inputs to the optimization.
-/

open Filter Topology Set

namespace AreaAlgebra.TwoOrders

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def First (P : Set H) (q x : H) (e : ℝ) : Prop :=
  ∀ z ∈ P, |inner ℝ z (x-q)| ≤ e*‖z‖*‖q‖

def Second (p x : H) (δ θ : ℝ) : Prop :=
  |2 * inner ℝ p x - δ| ≤ θ*δ

noncomputable def target (q p : H) (δ β γ : ℝ) : H :=
  β • q + (γ*δ / (2*‖p‖^2)) • p

noncomputable def cost (q p : H) (δ β γ : ℝ) :=
  β^2 * ‖q‖^2 + γ^2 * δ^2 / (4*‖p‖^2)

/-- A subspace projection vanishes if its range on local vectors is
orthogonal to the given vector. Here y is the stress projection of p. -/
theorem projectionZero {p y : H} (ortho : inner ℝ y p = 0)
    (proj : inner ℝ y (p-y) = 0) : y = 0 := by
  rw [inner_sub_right, ortho, zero_sub, neg_eq_zero, inner_self_eq_zero] at proj
  exact proj

theorem witness {p a : H} (negative : 2 * inner ℝ p a < 0) : p ≠ 0 := by
  rintro rfl
  simp at negative

theorem firstLower {P : Set H} {q x : H} {e : ℝ} (hq : q ∈ P)
    (hx : First P q x e) : (1-e)*‖q‖^2 ≤ inner ℝ q x := by
  have hh := hx q hq
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at hh
  linarith only [(abs_le.mp hh).1]

theorem secondLower {p x : H} {δ θ : ℝ} (hx : Second p x δ θ) :
    (1-θ)*δ/2 ≤ inner ℝ p x := by
  linarith only [(abs_le.mp hx).1]

theorem normTarget {q p : H} (hp : p ≠ 0) (hqp : inner ℝ q p = 0)
    (δ β γ : ℝ) : ‖target q p δ β γ‖^2 = cost q p δ β γ := by
  have hn := norm_pos_iff.mpr hp
  rw [target, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hqp,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs, cost]
  field_simp
  ring

theorem secondTarget {q p : H} (hp : p ≠ 0) (hqp : inner ℝ q p = 0)
    (δ β γ : ℝ) : 2 * inner ℝ p (target q p δ β γ) = γ*δ := by
  have hn := norm_pos_iff.mpr hp
  rw [target, inner_add_right, real_inner_smul_right, real_inner_comm q p, hqp,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- Subtract the two necessary components. The remaining squared norm
is a lower bound on the excess cost. -/
theorem excess {q p x : H} {δ β γ : ℝ} (hp : p ≠ 0)
    (hqp : inner ℝ q p = 0) (hβ : 0 ≤ β) (hγδ : 0 ≤ γ*δ)
    (h₁ : β*‖q‖^2 ≤ inner ℝ q x) (h₂ : γ*δ/2 ≤ inner ℝ p x) :
    cost q p δ β γ + ‖x - target q p δ β γ‖^2 ≤ ‖x‖^2 := by
  have hn := norm_pos_iff.mpr hp
  have h₃ := mul_le_mul_of_nonneg_left h₁ hβ
  have h₄ := mul_le_mul_of_nonneg_left h₂
    (div_nonneg hγδ (show 0 ≤ 2*‖p‖^2 by positivity))
  have he : γ*δ/(2*‖p‖^2)*(γ*δ/2) = γ^2*δ^2/(4*‖p‖^2) := by
    field_simp
    ring
  rw [he] at h₄
  rw [norm_sub_sq_real, normTarget hp hqp, real_inner_comm _ x, target,
    inner_add_left, real_inner_smul_left, real_inner_smul_left, cost]
  linarith only [h₃, h₄]

/-- Every first-order test is insensitive to the p component, even
when the approximating vector has a small error outside both rays. -/
theorem closeFirst {P : Set H} {q p x : H} {e δ β γ : ℝ}
    (ho : ∀ z ∈ P, inner ℝ z p = 0)
    (h : ‖x - target q p δ β γ‖ + |β-1| * ‖q‖ ≤ e*‖q‖) : First P q x e := by
  intro z hz
  have he : inner ℝ z (x-q) =
      inner ℝ z (x-target q p δ β γ) + (β-1)*inner ℝ z q := by
    rw [inner_sub_right, inner_sub_right, target, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, ho z hz]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h₁ := abs_real_inner_le_norm z (x-target q p δ β γ)
  have h₂ := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z q) (abs_nonneg (β-1))
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left h (norm_nonneg z)]

/-- Strict slack in both tests permits a dense sequence of bounded
approximants. The second test is scalar. The first is uniform in P. -/
theorem eventuallyBoth {P : Set H} {q p : H} {δ e θ β γ : ℝ} (hp : p ≠ 0)
    (hq : q ∈ P) (ho : ∀ z ∈ P, inner ℝ z p = 0)
    (h₁ : |β-1| * ‖q‖ < e*‖q‖) (h₂ : |γ*δ-δ| < θ*δ)
    {x : ℕ → H} (hx : Tendsto x atTop (𝓝 (target q p δ β γ))) :
    ∀ᶠ n in atTop, First P q (x n) e ∧ Second p (x n) δ θ := by
  have ha := (tendsto_iff_norm_sub_tendsto_zero.mp hx).add_const (|β-1| * ‖q‖)
  rw [zero_add] at ha
  have hb : Tendsto (fun n ↦ |2 * inner ℝ p (x n) - δ|) atTop (𝓝 |γ*δ-δ|) := by
    conv_rhs => rw [← secondTarget hp (ho q hq) δ β γ]
    exact (((tendsto_const_nhds.inner hx).const_mul 2).sub_const δ).abs
  filter_upwards [ha.eventually (gt_mem_nhds h₁), hb.eventually (gt_mem_nhds h₂)]
    with n hn hm
  exact ⟨closeFirst ho hn.le, hm.le⟩

/-- Sharp optimization for a family of realizable (vector, slope) pairs.
Density is only needed at positive linear combinations of q and p. -/
theorem price {P : Set H} {q p : H} {δ e θ : ℝ} (hq : q ∈ P)
    (hn : q ≠ 0) (hp : p ≠ 0) (ho : ∀ z ∈ P, inner ℝ z p = 0)
    (he : 0 < e) (he₁ : e < 1) (hθ : 0 < θ) (hθ₁ : θ < 1) (hd : 0 < δ)
    (realized : H → ℝ → Prop)
    (bound : ∀ x χ, realized x χ → ‖x‖^2 ≤ χ)
    (dense : ∀ β γ : ℝ, 0 < β → 0 < γ → ∃ x : ℕ → H,
      Tendsto x atTop (𝓝 (target q p δ β γ)) ∧ ∀ n, realized (x n) (‖x n‖^2)) :
    IsGLB {χ | ∃ x : H, realized x χ ∧ First P q x e ∧ Second p x δ θ}
      (cost q p δ (1-e) (1-θ)) := by
  constructor
  · rintro χ ⟨x,hr,hf,hs⟩
    have hex := excess hp (ho q hq) (sub_nonneg.mpr he₁.le)
      (mul_nonneg (sub_nonneg.mpr hθ₁.le) hd.le) (firstLower hq hf) (secondLower hs)
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (hex.trans (bound x χ hr))
  intro l hl
  have trial (r : ℝ) (hr : 0 < r) (hr₁ : r < 1) :
      l ≤ cost q p δ (1-r*e) (1-r*θ) := by
    have h₁ : |(1-r*e)-1| * ‖q‖ < e*‖q‖ := by
      rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos (mul_pos hr he)]
      exact mul_lt_mul_of_pos_right (by nlinarith only [mul_lt_mul_of_pos_right hr₁ he])
        (norm_pos_iff.mpr hn)
    have h₂ : |(1-r*θ)*δ-δ| < θ*δ := by
      rw [show (1-r*θ)*δ-δ = -(r*(θ*δ)) by ring, abs_neg, abs_of_pos (by positivity)]
      exact mul_lt_of_lt_one_left (by positivity) hr₁
    obtain ⟨x,hx,hreal⟩ := dense (1-r*e) (1-r*θ)
      (by nlinarith only [he₁, mul_lt_mul_of_pos_right hr₁ he])
      (by nlinarith only [hθ₁, mul_lt_mul_of_pos_right hr₁ hθ])
    rw [← normTarget hp (ho q hq)]
    apply ge_of_tendsto (hx.norm.pow 2)
    filter_upwards [eventuallyBoth hp hq ho h₁ h₂ hx] with n hh
    exact hl ⟨x n, hreal n, hh⟩
  have hc : Continuous (fun r : ℝ ↦ cost q p δ (1-r*e) (1-r*θ)) := by
    unfold cost
    fun_prop
  have hlim := hc.continuousWithinAt (x := 1) (s := Iio 1)
  have heq : l ≤ cost q p δ (1-1*e) (1-1*θ) := by
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr h
    exact trial r h hr
  simpa only [one_mul] using heq

omit [InnerProductSpace ℝ H] in
theorem positiveGap {q p : H} {δ e θ : ℝ} (hp : p ≠ 0) (hd : 0 < δ) (ht : θ < 1) :
    (1-e)^2*‖q‖^2 < cost q p δ (1-e) (1-θ) := by
  have hn := norm_pos_iff.mpr hp
  have h₁ := sub_pos.mpr ht
  exact lt_add_of_pos_right _ (by positivity)

/-- For several pulses let a solve the Gram system B a = u.
The shortest vector with second responses u is half the indicated
combination of the p i. Invertibility is established in the paper. -/
theorem several {ι : Type*} [Fintype ι] (p : ι → H) (a u : ι → ℝ)
    (h : ∀ i, ∑ j, a j * inner ℝ (p i) (p j) = u i) :
    let y := (1/2:ℝ) • ∑ i, a i • p i
    (∀ i, 2 * inner ℝ (p i) y = u i) ∧
    ‖y‖^2 = (∑ i, a i * u i)/4 ∧
    ∀ x : H, (∀ i, 2 * inner ℝ (p i) x = u i) → ‖y‖^2 + ‖x-y‖^2 = ‖x‖^2 := by
  intro y
  have hy : ∀ i, 2 * inner ℝ (p i) y = u i := by
    intro i
    simp only [y, real_inner_smul_right, inner_sum, h]
    ring
  have pair (x : H) (hx : ∀ i, 2 * inner ℝ (p i) x = u i) :
      inner ℝ y x = (∑ i, a i * u i)/4 := by
    simp only [y, real_inner_smul_left, sum_inner]
    rw [show (1/2:ℝ) = 2/4 by norm_num, div_mul_eq_mul_div, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← hx i]; ring
  have hn := pair y hy
  rw [real_inner_self_eq_norm_sq] at hn
  refine ⟨hy, hn, fun x hx ↦ ?_⟩
  rw [norm_sub_sq_real, real_inner_comm y x, pair x hx, hn]
  ring

end AreaAlgebra.TwoOrders
