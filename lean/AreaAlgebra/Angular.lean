import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cost of variance reduction and a random cutoff

The scalar price is the relative entropy of one centered Gaussian of
variance `1 - x` against the standard Gaussian. Its identification with a
lower bound on the marginal entropy of a general weight is an analytic
input. Here we prove series estimates for the price and the probability
identities used to realize prescribed variance reductions.

Coordinates start at zero. A cutoff `N` includes the coordinates `i < N`.
-/

open Filter Topology Finset

namespace AreaAlgebra.Angular

/-- Cost in nats of reducing one variance by the fraction `x`. -/
noncomputable def price (x : ℝ) : ℝ := (-x - Real.log (1 - x)) / 2

/-- The first term of the logarithmic tail gives the lower bound. Keeping
the same denominator in every term gives a geometric upper bound. -/
theorem priceBounds {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) :
    x ^ 2 / 4 ≤ price x ∧ price x ≤ x ^ 2 / (4 * (1 - x)) := by
  let f (n : ℕ) := x ^ (n + 1) / ((n : ℝ) + 1)
  have hlog : HasSum f (-Real.log (1 - x)) :=
    Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg hx])
  have htail : HasSum (fun n ↦ f (n + 1)) (-x - Real.log (1 - x)) := by
    apply (hasSum_nat_add_iff 1).mpr
    rw [sum_range_one, show f 0 = x by simp [f]]
    convert hlog using 1
    ring
  constructor
  · have hlo := sum_le_hasSum (range 1) (fun n _ ↦
      div_nonneg (pow_nonneg hx _) (by positivity)) htail
    rw [sum_range_one] at hlo
    norm_num [f] at hlo
    unfold price
    linarith
  · have hgeom := (hasSum_geometric_of_lt_one hx h1).mul_left (x ^ 2 / 2)
    have hdom (n : ℕ) : f (n + 1) ≤ x ^ 2 / 2 * x ^ n := by
      calc
        _ ≤ x ^ (n + 1 + 1) / 2 := div_le_div_of_nonneg_left (pow_nonneg hx _)
          (by norm_num) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
        _ = _ := by rw [pow_succ, pow_succ]; ring
    have hhi := hasSum_le hdom htail hgeom
    unfold price
    rw [show x ^ 2 / (4 * (1 - x)) = (x ^ 2 / 2 * (1 - x)⁻¹) / 2 by
      rw [div_mul_eq_div_div, div_eq_mul_inv (x ^ 2 / 4)]; ring]
    exact div_le_div_of_nonneg_right hhi (by norm_num)

/-- Universal cost of matching a finite list of marginal variances. -/
theorem finitePriceBound {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i < 1) :
    (∑ i ∈ s, a i ^ 2) / 4 ≤ ∑ i ∈ s, price (a i) := by
  rw [div_eq_mul_inv, sum_mul]
  exact sum_le_sum fun i hi ↦ by
    rw [← div_eq_mul_inv]
    exact (priceBounds (ha i hi) (h1 i hi)).1

/-- A tail argument suffices for the converse. No uniform cap below
one on the sequence is needed as a hypothesis. -/
theorem priceSummable_iff {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i < 1) :
    Summable (fun i ↦ price (a i)) ↔ Summable (fun i ↦ a i ^ 2) := by
  constructor
  · intro hs
    refine Summable.of_nonneg_of_le (fun i ↦ sq_nonneg _) ?_ (hs.mul_left 4)
    intro i
    linarith only [(priceBounds (ha i) (h1 i)).1]
  · intro hs
    obtain ⟨k, hk⟩ := eventually_atTop.1
      (hs.tendsto_atTop_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4))
    apply (summable_nat_add_iff k).mp
    refine Summable.of_nonneg_of_le ?_ ?_ ((summable_nat_add_iff k).mpr hs)
    · intro i
      exact (div_nonneg (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)).trans
        (priceBounds (ha _) (h1 _)).1
    · intro i
      have hsmall : a (i + k) ≤ 1 / 2 :=
        le_of_sq_le_sq (by linarith only [hk (i + k) (Nat.le_add_left k i)]) (by norm_num)
      apply (priceBounds (ha _) (h1 _)).2.trans
      conv_rhs => rw [← div_one (a (i + k) ^ 2)]
      exact div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one (by linarith)

/-- Unbounded sums of squared reductions force the marginal lower bound
itself to tend to infinity. -/
theorem priceDiverges {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i < 1)
    (hu : ∀ M : ℝ, ∃ n : ℕ, M ≤ ∑ i ∈ range n, a i ^ 2) :
    Tendsto (fun n ↦ ∑ i ∈ range n, price (a i)) atTop atTop := by
  refine Monotone.tendsto_atTop_atTop (monotone_nat_of_le_succ ?_) ?_
  · intro n
    rw [sum_range_succ]
    have := (priceBounds (ha n) (h1 n)).1
    linarith [sq_nonneg (a n)]
  · intro M
    obtain ⟨n, hn⟩ := hu (4 * M)
    have hbound := finitePriceBound (range n) a (fun i _ ↦ ha i) (fun i _ ↦ h1 i)
    exact ⟨n, by linarith only [hn, hbound]⟩

/-- The inputs to the random cutoff. Monotonicity need not be strict.
Infinite normalization will additionally require `a i → 0`. -/
structure Cutoff where
  a : ℕ → ℝ
  b : ℝ
  positive : 0 < b
  belowOne : b < 1
  nonnegative : ∀ i, 0 ≤ a i
  decreasing : Antitone a
  first : a 0 < b

namespace Cutoff

variable (P : Cutoff)

/-- The target probability of `N ≥ n`. -/
noncomputable def tail : ℕ → ℝ
  | 0 => 1
  | i + 1 => P.a i / P.b

theorem tail_nonneg (n : ℕ) : 0 ≤ P.tail n := by
  cases n with
  | zero => exact zero_le_one
  | succ i => exact div_nonneg (P.nonnegative i) P.positive.le

theorem tail_antitone : Antitone P.tail := by
  apply antitone_nat_of_succ_le
  intro i
  cases i with
  | zero => exact (div_le_one P.positive).mpr P.first.le
  | succ i => exact div_le_div_of_nonneg_right (P.decreasing (Nat.le_succ i)) P.positive.le

/-- Law of a finite cutoff. The atom at `m` absorbs the entire remaining tail. -/
noncomputable def cappedTail (m n : ℕ) : ℝ := if n ≤ m then P.tail n else 0

noncomputable def cappedMass (m n : ℕ) : ℝ := P.cappedTail m n - P.cappedTail m (n + 1)

theorem capped_nonneg (m n : ℕ) : 0 ≤ P.cappedMass m n := by
  unfold cappedMass cappedTail
  apply sub_nonneg.mpr
  split_ifs with h h'
  · exact P.tail_antitone (Nat.le_succ n)
  · exact False.elim (h' (Nat.le_of_succ_le h))
  · exact P.tail_nonneg n
  · exact le_rfl

theorem capped_zero {m n : ℕ} (hmn : m < n) : P.cappedMass m n = 0 := by
  simp [cappedMass, cappedTail, not_le.mpr hmn, not_le.mpr (Nat.lt_succ_of_lt hmn)]

private theorem partialMass (T : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, (T i - T (i + 1)) = T 0 - T n := by
  simpa only [neg_sub_neg] using sum_range_sub (fun i ↦ -T i) n

theorem capped_normalized (m : ℕ) : ∑ n ∈ range (m + 1), P.cappedMass m n = 1 := by
  unfold cappedMass
  rw [partialMass]
  simp [cappedTail, tail]

/-- Every target fraction up to the cap is realized exactly. -/
theorem capped_survival {m i : ℕ} (hi : i < m) :
    ∑ n ∈ Ico (i + 1) (m + 1), P.cappedMass m n = P.a i / P.b := by
  rw [sum_Ico_eq_sub _ (Nat.succ_le_succ hi.le), capped_normalized]
  unfold cappedMass
  rw [partialMass]
  simp [cappedTail, tail, Nat.succ_le_of_lt hi]

/-- Untruncated atom probabilities. -/
noncomputable def mass (n : ℕ) : ℝ := P.tail n - P.tail (n + 1)

theorem mass_nonneg (n : ℕ) : 0 ≤ P.mass n :=
  sub_nonneg.mpr (P.tail_antitone (Nat.le_succ n))

theorem tail_limit (h : Tendsto P.a atTop (𝓝 0)) :
    Tendsto P.tail atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [tail, zero_div] using h.div_const P.b

theorem normalized (h : Tendsto P.a atTop (𝓝 0)) : HasSum P.mass 1 := by
  apply (hasSum_iff_tendsto_nat_of_nonneg P.mass_nonneg _).mpr
  simpa only [mass, partialMass, tail, sub_zero] using (P.tail_limit h).const_sub 1

theorem survival (h : Tendsto P.a atTop (𝓝 0)) (i : ℕ) :
    HasSum (fun n ↦ P.mass (n + (i + 1))) (P.a i / P.b) := by
  apply (hasSum_nat_add_iff (i + 1)).mpr
  have he : ∑ n ∈ range (i + 1), P.mass n = 1 - P.a i / P.b :=
    partialMass P.tail (i + 1)
  rw [he, add_sub_cancel]
  exact P.normalized h

private theorem prefixSum (T z : ℕ → ℝ) (b : ℝ) (m : ℕ) :
    ∑ n ∈ range m, (T n - T (n + 1)) * (b * ∑ i ∈ range n, z i) =
      (∑ i ∈ range m, T (i + 1) * b * z i) - T m * (b * ∑ i ∈ range m, z i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ, sum_range_succ]
    ring

private theorem tail_mul (i : ℕ) : P.tail (i + 1) * P.b = P.a i :=
  div_mul_cancel₀ _ P.positive.ne'

/-- Setting `z i = (h i)²` gives the exact quadratic response of the finite
cutoff for any vector of shifts. -/
theorem capped_response (m : ℕ) (z : ℕ → ℝ) :
    ∑ n ∈ range (m + 1), P.cappedMass m n * (P.b * ∑ i ∈ range n, z i) =
      ∑ i ∈ range m, P.a i * z i := by
  unfold cappedMass
  rw [prefixSum, sum_range_succ]
  have hend : P.cappedTail m (m + 1) = 0 := by simp [cappedTail]
  rw [hend, zero_mul, zero_mul, add_zero, zero_mul, sub_zero]
  apply sum_congr rfl
  intro i hi
  rw [cappedTail, ite_eq_left (Nat.succ_le_of_lt (mem_range.mp hi)), tail_mul]

/-- The same identity holds for the whole law and summable nonnegative
data. The endpoint term is a vanishing survival probability times a
bounded partial sum. -/
theorem response (h : Tendsto P.a atTop (𝓝 0)) {z : ℕ → ℝ}
    (hz : ∀ i, 0 ≤ z i) (hs : Summable z) :
    HasSum (fun n ↦ P.mass n * (P.b * ∑ i ∈ range n, z i)) (∑' i, P.a i * z i) := by
  have ha (i : ℕ) : P.a i ≤ 1 :=
    le_trans (P.decreasing (Nat.zero_le i)) (P.first.trans P.belowOne).le
  have hsum : Summable (fun i ↦ P.a i * z i) :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (P.nonnegative i) (hz i))
      (fun i ↦ mul_le_of_le_one_left (hz i) (ha i)) hs
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ mul_nonneg (P.mass_nonneg n)
    (mul_nonneg P.positive.le (sum_nonneg (fun i _ ↦ hz i)))) _).mpr
  have hend := (P.tail_limit h).mul (hs.hasSum.tendsto_sum_nat.const_mul P.b)
  simpa only [mass, prefixSum, tail_mul, zero_mul, sub_zero] using
    hsum.hasSum.tendsto_sum_nat.sub hend

private theorem expRemainder {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.exp (-x) - (1 - x) ∧ Real.exp (-x) - (1 - x) ≤ x ^ 2 / 2 := by
  refine ⟨sub_nonneg.mpr (Real.one_sub_le_exp_neg x), ?_⟩
  rw [sub_le_iff_le_add, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have hp : 0 ≤ x ^ 2 / 2 + (1 - x) := by linarith [sq_nonneg (x - 1)]
  have he := mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg hx) hp
  linarith only [he, sq_nonneg (x ^ 2)]

/-- After Gaussian integration, the coherent expectation at amplitude
`r` with squared shift components `z` is this probability average. -/
noncomputable def mean (z : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑' n, P.mass n * Real.exp (-(r ^ 2 / 2 * (P.b * ∑ i ∈ range n, z i)))

/-- The quadratic response with a uniform, one-sided fourth-order remainder.
The Gaussian integration formula itself is an input. -/
theorem coherent_response (h : Tendsto P.a atTop (𝓝 0)) {z : ℕ → ℝ}
    (hz : ∀ i, 0 ≤ z i) (hs : Summable z) (r : ℝ) :
    P.mean z r - (1 - r ^ 2 / 2 * ∑' i, P.a i * z i) ∈
      Set.Icc 0 (r ^ 4 * P.b ^ 2 * (∑' i, z i) ^ 2 / 8) := by
  let x (n : ℕ) := r ^ 2 / 2 * (P.b * ∑ i ∈ range n, z i)
  let M := r ^ 4 * P.b ^ 2 * (∑' i, z i) ^ 2 / 8
  have hr : 0 ≤ r ^ 2 / 2 := div_nonneg (sq_nonneg _) (by norm_num)
  have hx (n : ℕ) : 0 ≤ x n :=
    mul_nonneg hr (mul_nonneg P.positive.le (sum_nonneg fun i _ ↦ hz i))
  have hbound (n : ℕ) : x n ^ 2 / 2 ≤ M := by
    have hsum := hs.sum_le_tsum (range n) (fun i _ ↦ hz i)
    have htop := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum P.positive.le) hr
    calc
      _ ≤ (r ^ 2 / 2 * (P.b * ∑' i, z i)) ^ 2 / 2 :=
        div_le_div_of_nonneg_right ((sq_le_sq₀ (hx n) ((hx n).trans htop)).mpr htop)
          (by norm_num)
      _ = M := by unfold M; ring
  have hmean : HasSum (fun n ↦ P.mass n * Real.exp (-(x n))) (P.mean z r) := by
    apply Summable.hasSum
    exact Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (P.mass_nonneg n) (Real.exp_pos _).le)
      (fun n ↦ mul_le_of_le_one_right (P.mass_nonneg n)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hx n)))) (P.normalized h).summable
  have hdiff := hmean.sub ((P.normalized h).sub ((P.response h hz hs).mul_left (r ^ 2 / 2)))
  have hterm (n : ℕ) :
      P.mass n * Real.exp (-(x n)) -
          (P.mass n - r ^ 2 / 2 * (P.mass n * (P.b * ∑ i ∈ range n, z i))) =
        P.mass n * (Real.exp (-(x n)) - (1 - x n)) := by unfold x; ring
  constructor
  · apply hasSum_le _ hasSum_zero hdiff
    intro n
    rw [hterm]
    exact mul_nonneg (P.mass_nonneg n) (expRemainder (hx n)).1
  · apply le_trans _ (one_mul M).le
    apply hasSum_le _ hdiff ((P.normalized h).mul_right M)
    intro n
    rw [hterm]
    exact mul_le_mul_of_nonneg_left ((expRemainder (hx n)).2.trans (hbound n)) (P.mass_nonneg n)

end Cutoff

end AreaAlgebra.Angular
