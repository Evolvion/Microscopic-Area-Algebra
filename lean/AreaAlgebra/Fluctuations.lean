import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Variance and exponential second-moment certificates for the paired readout.
The split-matrix Gaussian estimate and the physical polarization tests are
inputs. The variational inequality below is proved for finite distributions,
including weights that vanish on some outcomes.
-/

open Finset
namespace AreaAlgebra.Fluctuations

/-- The extra cost is orthogonal to the linear response. The vector b
can be taken to be the sum of the centered charges. -/
theorem linearFloor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x b T : H) (M : ℝ)
    (hx : inner ℝ x b = ‖b‖^2) (hb : inner ℝ b T = 0)
    (hT : inner ℝ x T ≤ -M) (ht : ‖T‖^2 ≤ 14*M) :
    ‖b‖^2 + M/14 ≤ ‖x‖^2 := by
  have he := sq_nonneg ‖(x-b) + (1/14 : ℝ) • T‖
  rw [norm_add_sq_real, norm_sub_sq_real, hx, real_inner_smul_right,
    inner_sub_left, hb, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at he
  linarith

private theorem pointwise {y C : ℝ} (b : ℝ) (hy : 0 ≤ y) (hc : 0 < C) :
    y * (b - Real.log C) ≤ Real.exp b + y^2/C - 2*y := by
  rcases hy.eq_or_lt with h | h
  · rw [← h]
    simpa using (Real.exp_pos b).le
  have ha := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos b) h)) h.le
  have hd := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos h hc)) h.le
  rw [Real.log_div (Real.exp_pos b).ne' h.ne', Real.log_exp,
    mul_sub y (Real.exp b/y), mul_div_cancel₀ _ h.ne'] at ha
  rw [Real.log_div h.ne' hc.ne', mul_sub y (y/C), ← mul_div_assoc, ← sq] at hd
  linarith

/-- A direct finite variational inequality. The density y is F/w and
b is the test score minus an upper bound on its log moment. -/
theorem logMoment {ι : Type*} (s : Finset ι) (μ y b : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ μ i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (h₁ : ∑ i ∈ s, μ i * y i = 1)
    (he : ∑ i ∈ s, μ i * Real.exp (b i) ≤ 1) :
    ∑ i ∈ s, μ i * y i * b i ≤ Real.log (∑ i ∈ s, μ i * (y i)^2) := by
  let C := ∑ i ∈ s, μ i * (y i)^2
  have hc : 0 < C := by
    have hex : ∃ i ∈ s, 0 < μ i * y i := by
      by_contra! h
      linarith only [h₁, sum_nonpos h]
    obtain ⟨i, hi, hiy⟩ := hex
    exact sum_pos' (fun j hj ↦ mul_nonneg (hp j hj) (sq_nonneg _))
      ⟨i, hi, mul_pos (pos_of_mul_pos_left hiy (hy i hi))
        (pow_pos (pos_of_mul_pos_right hiy (hp i hi)) 2)⟩
  have aux (i : ι) (hi : i ∈ s) :
      μ i*y i*b i - μ i*y i*Real.log C ≤
      μ i*Real.exp (b i) + μ i*(y i)^2/C - 2*(μ i*y i) := by
    have h := mul_le_mul_of_nonneg_left (pointwise (b i) (hy i hi) hc) (hp i hi)
    rw [mul_sub (μ i) (Real.exp (b i) + _), mul_add, ← mul_div_assoc] at h
    linarith
  have hh := sum_le_sum aux
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← sum_mul,
    ← sum_div, ← mul_sum, h₁, show (∑ i ∈ s, μ i * (y i)^2) = C from rfl, div_self hc.ne'] at hh
  change _ ≤ Real.log C
  linarith
/-- The sub-Gaussian estimate for the split score gives an exponential
variance price. y is the normalized area and T is the sum of tested pairs. -/
theorem exponentialFloor {ι : Type*} (s : Finset ι) (μ y T : ι → ℝ)
    {w M : ℝ} (hw : 1 ≤ w)
    (hp : ∀ i ∈ s, 0 ≤ μ i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (h₁ : ∑ i ∈ s, μ i * y i = 1)
    (hr : ∑ i ∈ s, μ i * y i * T i ≤ -M/w)
    (hmgf : ∀ t : ℝ, 0 ≤ t → 16*14^2*t^2 ≤ 1/2 →
      ∑ i ∈ s, μ i * Real.exp (-t*T i) ≤ Real.exp (224*M*t^2)) :
    M/(896*w^2) ≤ Real.log (∑ i ∈ s, μ i * (y i)^2) := by
  let t := 1/(448*w)
  have hw' : 0 < w := by linarith
  have ht : 0 < t := by unfold t; positivity
  have hsmall : 16*14^2*t^2 ≤ 1/2 := by
    unfold t
    field_simp
    nlinarith
  let b := fun i ↦ -t*T i - 224*M*t^2
  have he : (∑ i ∈ s, μ i * Real.exp (b i)) ≤ 1 := by
    unfold b
    simp_rw [Real.exp_sub, ← mul_div_assoc, ← sum_div]
    exact (div_le_one (Real.exp_pos _)).mpr (hmgf t ht.le hsmall)
  apply le_trans _ (logMoment s μ y b hp hy h₁ he)
  have hb (i : ι) : μ i*y i*b i =
      -t*(μ i*y i*T i) - μ i*y i*(224*M*t^2) := by unfold b; ring
  simp_rw [hb, sum_sub_distrib, ← mul_sum, ← sum_mul, h₁, one_mul]
  have hc := mul_le_mul_of_nonpos_left hr (neg_nonpos.mpr ht.le)
  exact (le_of_eq (show M/(896*w^2) = -t*(-M/w) - 224*M*t^2 by
    unfold t
    field_simp
    ring)).trans (by linarith only [hc])
/-- The nonzero total mass on the first two available bins forces a
squared bin norm of at least one eighth. -/
theorem firstTwo (a b : ℝ) (h : 1/2 ≤ a+b) :
    1/8 ≤ a^2+b^2 := by
  nlinarith only [sq_nonneg (a-b),
    mul_self_le_mul_self (show (0:ℝ) ≤ 1/2 by norm_num) h]

/-- Rowwise overlap bound from a one-sided comparison of bin masses. -/
theorem binOverlap {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (r D : ℝ) (hd : 0 ≤ D) (hr : r ≤ D)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hp : ∀ i ∈ s, D/2*q i ≤ p i)
    (hm : 1/8 ≤ ∑ i ∈ s, (q i)^2) :
    r ≤ 16*∑ i ∈ s, p i*q i := by
  have he : D/2*(∑ i ∈ s, (q i)^2) ≤ ∑ i ∈ s, p i*q i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi ↦ by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hp i hi) (hq i hi)
  linarith only [he, hr, mul_le_mul_of_nonneg_left hm hd]

private theorem expand {L J : Type*} [Fintype L] [Fintype J] (a : J → ℝ) (f : J → L → ℝ) :
      ∑ k, (∑ i, a i*f i k)^2 =
      ∑ i, ∑ j, (a i*a j)*∑ k, f i k*f j k := by
    simp_rw [sq, sum_mul_sum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring

/-- Domination of all pairwise overlaps passes to every nonnegative
combination, including packets mixed across many shells. -/
theorem combineOverlaps {ι κ J : Type*} [Fintype ι] [Fintype κ] [Fintype J]
    (a : J → ℝ) (r : J → ι → ℝ) (p : J → κ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (h : ∀ i j, (∑ k, r i k*r j k) ≤ 16*∑ l, p i l*p j l) :
    (∑ k, (∑ i, a i*r i k)^2) ≤ 16*∑ l, (∑ i, a i*p i l)^2 := by
  rw [expand a r, expand a p, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [mul_sum]
  exact sum_le_sum fun j _ ↦ by
    rw [mul_left_comm (16:ℝ)]
    exact mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (ha i) (ha j))

/-- The chosen group factors are positive and pay a bounded second moment. -/
theorem positiveFactor {w B Y Z : ℝ} (hw : 600 ≤ w)
    (hb : |B| ≤ 1) (hyz : |Y*Z| ≤ 28) : 0 < 1+(B-20*Y*Z)/w := by
  have hw' : 0 < w := by linarith
  rw [← neg_lt_iff_pos_add, ← neg_div, div_lt_iff₀ hw']
  nlinarith only [hw, (abs_le.mp hb).1, (abs_le.mp hyz).2]

theorem upperLogMoment {ι : Type*} (s : Finset ι) (v : ι → ℝ) {w : ℝ}
    (hw : 0 < w) (hv : ∀ i ∈ s, 0 ≤ v i) (hu : ∀ i ∈ s, v i ≤ 19601) :
    Real.log (∏ i ∈ s, (1+v i/w^2)) ≤ 19601*s.card/w^2 := by
  have hp (i : ι) (hi : i ∈ s) : 0 < 1+v i/w^2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (hv i hi) (pow_pos hw 2).le)
  rw [Real.log_prod fun i hi ↦ (hp i hi).ne']
  have aux (i : ι) (hi : i ∈ s) : Real.log (1+v i/w^2) ≤ 19601/w^2 := by
    have := Real.log_le_sub_one_of_pos (hp i hi)
    linarith only [this, div_le_div_of_nonneg_right (hu i hi) (sq_nonneg w)]
  exact (sum_le_sum aux).trans (le_of_eq (by rw [sum_const, nsmul_eq_mul]; ring))

end AreaAlgebra.Fluctuations
