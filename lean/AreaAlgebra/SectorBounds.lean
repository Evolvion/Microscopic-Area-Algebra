import AreaAlgebra.MultiReadout
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite readout tests at displacement 1/√3

Evaluate the displaced-number recurrence with integer coefficients.
The score uses the original trace inequality, separately from the
rounded intercepts and slopes in the paper. All comparisons below
use kernel reduction and rational bounds on the exponential.
-/

namespace AreaAlgebra.SectorBounds

/-- Two consecutive coefficients, starting with C₀ and C₋₁. -/
def coefficients (k : ℕ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | j+1 =>
    let (a,b) := coefficients k j
    ((1+3*((j:ℤ)-k))*a-3*j*b, a)

/-- Probability without its common factor exp(−1/3). -/
def entry (k j : ℕ) : ℚ :=
  ((coefficients k j).1 : ℚ)^2 / (3^(k+j) * (k.factorial:ℚ) * j.factorial)

def lower : ℚ := 7165313105/10000000000
def upper : ℚ := 7165313106/10000000000
def overlap : ℚ := 9999/10000

/-- The first R entries work simultaneously at R = 11, 12 and 13. -/
def cap (j : ℕ) : ℚ :=
  (([8465,5760,5800,5800,5416,4856,4861,4856,4861,4744,4526,4226,4201] : List ℕ)[j]?.getD 0 : ℕ)
    / (10000:ℚ)

def weight (j : ℕ) : ℚ := 1/(1+cap j)

def retained (R j : ℕ) : ℚ := ∑ k ∈ Finset.range R, upper * entry k j

def amplitude (R j : ℕ) : ℚ :=
  ∑ k ∈ Finset.range R, overlap^k * (lower * entry k j)

def score (R : ℕ) (b : ℚ) : ℚ :=
  ∑ j ∈ Finset.range R, weight j * (1 + amplitude R j ^ 2 - b * (1 + retained R j))

def box : Bool := (List.range 13).all fun j ↦
  (List.range 13).all fun k ↦ decide (upper * entry k j ≤ cap j ^ 2 ∧
    upper * entry k j ≤ cap k ^ 2)

theorem entries : box = true := by decide +kernel

theorem scores :
    11 < score 11 (14726/100000) ∧ 12 < score 12 (15569/100000) ∧
    13 < score 13 (16301/100000) := by decide +kernel

/-- A ten-term elementary bound is enough for the small examples. -/
theorem exponential :
    (lower:ℝ) ≤ Real.exp (-(1/3)) ∧ Real.exp (-(1/3)) ≤ (upper:ℝ) := by
  have ha := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1/3 by norm_num) 10
  have hb := Real.exp_bound' (show (0:ℝ) ≤ 1/3 by norm_num)
    (by norm_num) (show 0 < 10 by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at ha hb
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _), div_le_iff₀ (Real.exp_pos _)]
  norm_num [lower, upper]
  constructor <;> linarith

noncomputable def prob (k j : ℕ) : ℝ := Real.exp (-(1/3)) * (entry k j : ℝ)

theorem enclose (k j : ℕ) :
    0 ≤ (lower:ℝ)*(entry k j:ℝ) ∧ (lower:ℝ)*(entry k j:ℝ) ≤ prob k j ∧
    prob k j ≤ (upper:ℝ)*(entry k j:ℝ) := by
  have hx : 0 ≤ (entry k j:ℝ) := by unfold entry; positivity
  exact ⟨mul_nonneg (by norm_num [lower]) hx, mul_le_mul_of_nonneg_right exponential.1 hx,
    mul_le_mul_of_nonneg_right exponential.2 hx⟩

theorem admissible {k j : ℕ} (hk : k < 13) (hj : j < 13) :
    (weight k:ℝ)*(weight j:ℝ)*prob k j ≤ (1-(weight k:ℝ))*(1-(weight j:ℝ)) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp entries j
    (List.mem_range.mpr hj)) k (List.mem_range.mpr hk)
  have he := of_decide_eq_true h
  have h₁ : (upper:ℝ)*(entry k j:ℝ) ≤ (cap k:ℝ)^2 := by exact_mod_cast he.2
  have h₂ : (upper:ℝ)*(entry k j:ℝ) ≤ (cap j:ℝ)^2 := by exact_mod_cast he.1
  have cap0 : ∀ i, 0 ≤ (cap i:ℝ) := by intro i; unfold cap; positivity
  have hb := (enclose k j).2.2
  unfold weight
  push_cast
  exact MultiReadout.weights _ _ _ (cap0 k) (cap0 j) (hb.trans h₁) (hb.trans h₂)

theorem weightBound (j : ℕ) : 0 ≤ (weight j:ℝ) ∧ (weight j:ℝ) ≤ 1 := by
  have h : 0 ≤ (cap j:ℝ) := by unfold cap; positivity
  unfold weight
  push_cast
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

/-- Only the rotation amplitude needs the lower overlap threshold.
For the error coefficient use an upper bound on the retained mass. -/
theorem row (R j : ℕ) (c : ℝ) (hc : 0.9999 ≤ c) :
    0 ≤ (amplitude R j:ℝ) ∧
    (amplitude R j:ℝ) ≤ ∑ k ∈ Finset.range R, c^k * prob k j ∧
    (∑ k ∈ Finset.range R, prob k j) ≤ (retained R j:ℝ) := by
  have hx : 0 ≤ (overlap:ℝ) := by norm_num [overlap]
  have hy : (overlap:ℝ) ≤ c := by norm_num [overlap]; linarith
  unfold amplitude retained
  push_cast
  refine ⟨Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hx k) (enclose k j).1,
    Finset.sum_le_sum fun k _ ↦ ?_, Finset.sum_le_sum fun k _ ↦ (enclose k j).2.2⟩
  exact mul_le_mul (pow_le_pow_left₀ hx hy _) (enclose k j).2.1 (enclose k j).1
    (pow_nonneg (hx.trans hy) _)

/-- Equation (247) for every admissible family of weights, at fixed
displacement 1/√3. The measurement and oscillator reduction supplies
this input for each cutoff R strictly below the number of labels. -/
def TraceTest (R : ℕ) (c e : ℝ) : Prop :=
  ∀ w : ℕ → ℝ, (∀ j < R, 0 ≤ w j ∧ w j ≤ 1) →
    (∀ k < R, ∀ j < R, w k*w j*prob k j ≤ (1-w k)*(1-w j)) →
    (∑ j ∈ Finset.range R, w j *
      (1 + (∑ k ∈ Finset.range R, c^k * prob k j)^2 -
        e * (1 + ∑ k ∈ Finset.range R, prob k j))) ≤ (R:ℝ)

open scoped InnerProductSpace

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype κ]

/-- Pull a nonnegative test weight into the vector, including weight zero. -/
noncomputable def scale (w : ℝ) (x : E) := (Real.sqrt w : ℂ) • x

theorem scaleNorm (x : E) {w : ℝ} (hw : 0 ≤ w) :
    ‖scale w x‖^2 = w * ‖x‖^2 := by
  rw [scale, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg
    (Real.sqrt_nonneg _), Real.sq_sqrt hw]

theorem scaleInner (x y : E) {w : ℝ} (hw : 0 ≤ w) :
    ‖⟪scale w x,y⟫_ℂ‖^2 = w * ‖⟪x,y⟫_ℂ‖^2 := by
  rw [scale, inner_smul_left, norm_mul, mul_pow, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hw]

/-- The extension of a weight by zero handles all labels above the cutoff.
Here g is a rank-one decomposition of the joint effects. -/
theorem ofReadout {R m : ℕ} (hm : R < m) (c e : ℝ) (u v : Fin m → E)
    (g : Fin m → Fin m → κ → E)
    (hu : ∀ i, ‖u i‖^2 ≤ 1) (hv : ∀ j, ‖v j‖^2 ≤ 1)
    (hp : ∀ i j : Fin m, i.val < R → j.val < R → ‖⟪u i,v j⟫_ℂ‖^2 ≤ prob i.val j.val)
    (ht : ∑ i, ∑ j, ∑ k, ‖g i j k‖^2 = (R:ℝ))
    (ha : ∀ i : Fin m, i.val < R → 1-e ≤ ∑ j, ∑ k, ‖⟪u i,g i j k⟫_ℂ‖^2)
    (hb : ∀ j : Fin m, j.val < R →
      (∑ k ∈ Finset.range R, c^k * prob k j.val)^2 -
        e * (∑ k ∈ Finset.range R, prob k j.val) ≤ ∑ i, ∑ k, ‖⟪v j,g i j k⟫_ℂ‖^2) :
    TraceTest R c e := by
  intro w hw hpair
  let W := fun i : Fin m ↦ if i.val < R then w i.val else 0
  have hw' (i : Fin m) : 0 ≤ W i ∧ W i ≤ 1 := by
    unfold W
    split
    · exact hw _ ‹_›
    · norm_num
  have hh (i : Fin m) (x : E) (h : ‖x‖^2 ≤ 1) : ‖scale (W i) x‖^2 ≤ W i := by
    rw [scaleNorm x (hw' i).1]
    exact mul_le_of_le_one_right (hw' i).1 h
  have h₁ := fun i ↦ (hh i (u i) (hu i)).trans (hw' i).2
  have h₂ := fun j ↦ (hh j (v j) (hv j)).trans (hw' j).2
  have hgram (i j : Fin m) :
      ‖⟪scale (W i) (u i),scale (W j) (v j)⟫_ℂ‖^2 ≤
        (1-‖scale (W i) (u i)‖^2)*(1-‖scale (W j) (v j)‖^2) := by
    rw [scaleInner _ _ (hw' i).1, norm_inner_symm, scaleInner _ _ (hw' j).1,
      norm_inner_symm, ← mul_assoc]
    refine le_trans (b := (1-W i)*(1-W j)) ?_ (mul_le_mul
      (sub_le_sub_left (hh i _ (hu i)) _) (sub_le_sub_left (hh j _ (hv j)) _)
      (sub_nonneg.mpr (hw' j).2) (sub_nonneg.mpr (h₁ i)))
    by_cases hi : i.val < R
    · by_cases hj : j.val < R
      · refine (mul_le_mul_of_nonneg_left (hp i j hi hj)
          (mul_nonneg (hw' i).1 (hw' j).1)).trans ?_
        simpa [W, hi, hj] using hpair i.val hi j.val hj
      · rw [show W j = 0 by simp [W,hj], mul_zero, zero_mul, sub_zero, mul_one]
        exact sub_nonneg.mpr (hw' i).2
    · rw [show W i = 0 by simp [W,hi], zero_mul, zero_mul, sub_zero, one_mul]
      exact sub_nonneg.mpr (hw' j).2
  let s := Finset.univ.map (Fin.castLEEmb hm.le)
  have below {i : Fin m} (hi : i ∈ s) : i.val < R := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact j.isLt
  have h := MultiReadout.witness s (fun i ↦ scale (W i) (u i))
    (fun j ↦ scale (W j) (v j)) g R e W
    (fun j ↦ ∑ k ∈ Finset.range R, c^k * prob k j.val)
    (fun j ↦ ∑ k ∈ Finset.range R, prob k j.val) h₁ h₂ hgram ht
    (fun i hi ↦ by
      simp_rw [scaleInner _ _ (hw' i).1, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (ha i (below hi)) (hw' i).1)
    (fun j hj ↦ by
      simp_rw [scaleInner _ _ (hw' j).1, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hb j (below hj)) (hw' j).1)
  unfold s at h
  rw [Finset.sum_map] at h
  rw [Finset.sum_range]
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) h
  intro i _
  simp [W, i.isLt]

/-- The trace inequality persists at the infimum without assuming a
measurement attains it. Each fixed weighted score is continuous in e. -/
theorem infimum {R : ℕ} {c : ℝ} {S : Set ℝ} (hne : S.Nonempty) (hb : BddBelow S)
    (ht : ∀ e ∈ S, TraceTest R c e) : TraceTest R c (sInf S) := by
  intro w hw hp
  let f := fun e : ℝ ↦ ∑ j ∈ Finset.range R, w j *
    (1 + (∑ k ∈ Finset.range R, c^k * prob k j)^2 -
      e * (1 + ∑ k ∈ Finset.range R, prob k j))
  have hf : Continuous f := by unfold f; fun_prop
  have h : closure S ⊆ {e | f e ≤ (R:ℝ)} :=
    closure_minimal (fun e he ↦ ht e he w hw hp) (isClosed_le hf continuous_const)
  exact h (csInf_mem_closure hne hb)

/-- Transfer a strict rational score to a strict lower error bound.
No rounded intercept or slope is assumed. -/
theorem transfer {R : ℕ} (hR : R ≤ 13) {c e : ℝ} (hc : 0.9999 ≤ c)
    (ht : TraceTest R c e) {b : ℚ} (hb : 0 ≤ b) (hs : (R:ℚ) < score R b) :
    (b:ℝ) < e := by
  by_contra! h
  have hw := ht (fun j ↦ (weight j:ℝ)) (fun j _ ↦ weightBound j)
    (fun _ hk _ hj ↦ admissible (hk.trans_le hR) (hj.trans_le hR))
  have hs' : (R:ℝ) < (score R b:ℝ) := by exact_mod_cast hs
  have hb' : (0:ℝ) ≤ b := by exact_mod_cast hb
  unfold score at hs'
  push_cast at hs'
  refine hs'.not_ge (le_trans (Finset.sum_le_sum ?_) hw)
  intro j _
  obtain ⟨hl,hh,htop⟩ := row R j c hc
  have nonneg : 0 ≤ ∑ k ∈ Finset.range R, prob k j :=
    Finset.sum_nonneg fun k _ ↦ (enclose k j).1.trans (enclose k j).2.1
  refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ ?_) (weightBound j).1
  · exact add_le_add_right (pow_le_pow_left₀ hl hh 2) _
  · exact mul_le_mul h (by gcongr) (by linarith only [nonneg]) hb'

/-- The same integer recurrence and caps yield all three small tests. -/
theorem smallExamples {c e : ℝ} (hc : 0.9999 ≤ c) :
    (TraceTest 11 c e → 0.14726 < e) ∧ (TraceTest 12 c e → 0.15569 < e) ∧
    (TraceTest 13 c e → 0.16301 < e) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hh := transfer (by decide : 11 ≤ 13) hc h (by norm_num : (0:ℚ) ≤ 14726/100000)
      (by simpa only [Nat.cast_ofNat] using scores.1)
    norm_num at hh
    linarith
  · have hh := transfer (by decide : 12 ≤ 13) hc h (by norm_num : (0:ℚ) ≤ 15569/100000)
      (by simpa only [Nat.cast_ofNat] using scores.2.1)
    norm_num at hh
    linarith
  · have hh := transfer (by decide : 13 ≤ 13) hc h (by norm_num : (0:ℚ) ≤ 16301/100000)
      (by simpa only [Nat.cast_ofNat] using scores.2.2)
    norm_num at hh
    linarith

/-- Eleven resolved levels and one overflow label beat the binary maximum. -/
theorem twelve {c e : ℝ} (hc : 0.9999 ≤ c) (ht : TraceTest 11 c e) :
    (2-Real.sqrt 2)/4 < e := by
  have hh := (smallExamples (e := e) hc).1 ht
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hl := Real.sqrt_nonneg 2
  have hu : 1.414 < Real.sqrt 2 := by nlinarith
  linarith

end AreaAlgebra.SectorBounds
