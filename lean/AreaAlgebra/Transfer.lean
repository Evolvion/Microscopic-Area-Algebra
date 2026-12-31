import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transfer of a quadratic excess

The inputs are a scalar row estimate and, for the last theorem, the
parallelogram identity. Their derivation from regional algebras and packet
geometry is separate. All square roots below denote nonnegative roots.
-/

namespace AreaAlgebra.Transfer

/-- Completing the square for a unit row gives the linear loss in `t`. -/
theorem completion (a b : ℝ) {t u : ℝ} (h : t ^ 2 + u ^ 2 = 1) :
    (1 + t) * (t * (a ^ 2 + b ^ 2) + b ^ 2 - (t * a + u * b) ^ 2) =
      t * (u * a - (1 + t) * b) ^ 2 := by
  have hi := congrArg (fun y : ℝ ↦ (t * a ^ 2 + (1 + t) * b ^ 2) * y) h
  linarith only [hi]

/-- A nonnegative output bounded by a unit row has at most a linear
increase in squared norm over the second input. -/
theorem excessBound {a b t u δ x : ℝ} (ht : 0 ≤ t) (hd : t ≤ δ)
    (h : t ^ 2 + u ^ 2 = 1) (hx : 0 ≤ x) (hrow : x ≤ t * a + u * b) :
    x ^ 2 - b ^ 2 ≤ δ * (a ^ 2 + b ^ 2) := by
  have hcomp : 0 ≤ t * (a ^ 2 + b ^ 2) + b ^ 2 - (t * a + u * b) ^ 2 := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 1 + t by linarith)
    rw [completion a b h]
    exact mul_nonneg ht (sq_nonneg _)
  have hx₂ := (sq_le_sq₀ hx (hx.trans hrow)).mpr hrow
  have hδ := mul_le_mul_of_nonneg_right hd (add_nonneg (sq_nonneg a) (sq_nonneg b))
  linarith only [hx₂, hcomp, hδ]

/-- Equality in the scalar estimate at any nonnegative first component.
The extremizing input is `(1 + t, u)`. -/
theorem excessSharp {t u : ℝ} (ht : 0 ≤ t) (h : t ^ 2 + u ^ 2 = 1) :
    0 < t * (1 + t) + u * u ∧
      (t * (1 + t) + u * u) ^ 2 - u ^ 2 = t * ((1 + t) ^ 2 + u ^ 2) := by
  have hrow : t * (1 + t) + u * u = 1 + t := by linarith only [h]
  rw [hrow]
  have hi := congrArg (fun y : ℝ ↦ (1 + t) * y) h
  constructor
  · linarith
  · linarith only [hi]

/-- When the second input is zero, the squared output pays only the
square of the transfer error. -/
theorem zeroExcessBound {a t δ x : ℝ} (ha : 0 ≤ a) (hd : t ≤ δ)
    (hx : 0 ≤ x) (hrow : x ≤ t * a) : x ^ 2 ≤ δ ^ 2 * a ^ 2 := by
  have h := hrow.trans (mul_le_mul_of_nonneg_right hd ha)
  rw [← mul_pow]
  exact (sq_le_sq₀ hx (hx.trans h)).mpr h

/-- A lower bound `q` on the output forces the radicand to be nonnegative
and gives a lower bound on the transfer error. The second rotated
coordinate may have either sign. -/
theorem inverseBound {a b t u δ x q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : t ≤ δ) (h : t ^ 2 + u ^ 2 = 1)
    (hq : 0 ≤ q) (hqx : q ≤ x) (hrow : x ≤ t * a + u * b) :
    q ^ 2 ≤ a ^ 2 + b ^ 2 ∧
      a * q - b * Real.sqrt (a ^ 2 + b ^ 2 - q ^ 2) ≤ δ * (a ^ 2 + b ^ 2) := by
  have hrot : (t * a + u * b) ^ 2 + (u * a - t * b) ^ 2 = a ^ 2 + b ^ 2 := by
    have hi := congrArg (fun y : ℝ ↦ (a ^ 2 + b ^ 2) * y) h
    linarith only [hi]
  have hy := hqx.trans hrow
  have hy₂ := (sq_le_sq₀ hq (hq.trans hy)).mpr hy
  have hz : (u * a - t * b) ^ 2 ≤ a ^ 2 + b ^ 2 - q ^ 2 := by
    linarith only [hrot, hy₂]
  constructor
  · linarith only [hz, sq_nonneg (u * a - t * b)]
  · calc
      _ ≤ a * (t * a + u * b) - b * (u * a - t * b) :=
        sub_le_sub (mul_le_mul_of_nonneg_left hy ha)
          (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hz) hb)
      _ = t * (a ^ 2 + b ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hd (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The inverse test in squared units: `B` is lost radiation, `P` the
parent excess, and `C` the child excess. The two upper budgets and the
lower target can all be inexact. -/
theorem inverseBudget {t u δ B P C s e q : ℝ} (ht : 0 ≤ t) (hd : t ≤ δ)
    (hu : 0 ≤ u) (h : t ^ 2 + u ^ 2 = 1)
    (hB : 0 ≤ B) (hBs : B ≤ s) (hP : 0 ≤ P) (hPe : P ≤ e)
    (heq : e < q) (hqC : q ≤ C)
    (hrow : Real.sqrt C ≤ t * Real.sqrt B + u * Real.sqrt P) :
    q ≤ s + e ∧
      (Real.sqrt (s * q) - Real.sqrt (e * (s + e - q))) / (s + e) ≤ δ := by
  have hs := hB.trans hBs
  have he := hP.trans hPe
  have hq := lt_of_le_of_lt he heq
  have hrow' := hrow.trans (add_le_add
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hBs) ht)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hPe) hu))
  obtain ⟨hb, hi⟩ := inverseBound (Real.sqrt_nonneg s) (Real.sqrt_nonneg e)
    hd h (Real.sqrt_nonneg q) (Real.sqrt_le_sqrt hqC) hrow'
  rw [Real.sq_sqrt hq.le, Real.sq_sqrt hs, Real.sq_sqrt he] at hb
  refine ⟨hb, (div_le_iff₀ (lt_of_lt_of_le hq hb)).mpr ?_⟩
  rw [Real.sqrt_mul hs, Real.sqrt_mul he]
  simpa only [Real.sq_sqrt hq.le, Real.sq_sqrt he, Real.sq_sqrt hs] using hi

/-- Saturating a magnetic third with zero parent excess imposes the
stated radiation ratio even if the transfer constant is as large as one. -/
theorem magneticNecessary {t δ SParent SChild x : ℝ}
    (ht : 0 ≤ t) (hd : t ≤ δ) (hδ : δ ≤ 1) (hs : SChild ≤ SParent)
    (hx : 0 ≤ x) (hrow : x ≤ t * Real.sqrt (SParent - SChild))
    (hmag : SChild / 3 ≤ x ^ 2) :
    SChild ≤ 3 * δ ^ 2 * (SParent - SChild) ∧ 4 * SChild / 3 ≤ SParent := by
  have hb := zeroExcessBound (Real.sqrt_nonneg _) hd hx hrow
  rw [Real.sq_sqrt (sub_nonneg.mpr hs)] at hb
  have hh := mul_le_mul_of_nonneg_right
    ((sq_le_sq₀ (ht.trans hd) zero_le_one).mpr hδ) (sub_nonneg.mpr hs)
  constructor <;> linarith only [hb, hh, hmag]

/-- For a requested output strictly above the second input and no larger
than the total norm, a nonnegative unit row realizes the inverse bound. -/
theorem equalityRow {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hbq : b < q)
    (hqs : q ≤ Real.sqrt (a ^ 2 + b ^ 2)) :
    ∃ t u : ℝ, 0 < t ∧ t ≤ 1 ∧ 0 ≤ u ∧ t ^ 2 + u ^ 2 = 1 ∧
      t * a + u * b = q ∧
      t * (a ^ 2 + b ^ 2) = a * q - b * Real.sqrt (a ^ 2 + b ^ 2 - q ^ 2) := by
  let S := a ^ 2 + b ^ 2
  let r := Real.sqrt (S - q ^ 2)
  have hq := lt_of_le_of_lt hb hbq
  have hs : 0 < S := Real.sqrt_pos.mp (lt_of_lt_of_le hq hqs)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr₂ : r ^ 2 = S - q ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr ((Real.le_sqrt hq.le hs.le).mp hqs))
  let t := (a * q - b * r) / S
  let u := (b * q + a * r) / S
  have hpos : b * r < a * q := by
    apply (sq_lt_sq₀ (mul_nonneg hb hr) (mul_nonneg ha hq.le)).mp
    have hi := mul_lt_mul_of_pos_right ((sq_lt_sq₀ hb hq.le).mpr hbq) hs
    rw [mul_pow, hr₂, mul_pow]
    dsimp [S] at hi ⊢
    linarith only [hi]
  have ht : 0 < t := div_pos (sub_pos.mpr hpos) hs
  have hu : 0 ≤ u :=
    div_nonneg (add_nonneg (mul_nonneg hb hq.le) (mul_nonneg ha hr)) hs.le
  have htS : t * S = a * q - b * r := div_mul_cancel₀ _ hs.ne'
  have huS : u * S = b * q + a * r := div_mul_cancel₀ _ hs.ne'
  have hunit : t ^ 2 + u ^ 2 = 1 := by
    apply (mul_left_inj' (pow_ne_zero 2 hs.ne')).mp
    rw [add_mul, ← mul_pow, ← mul_pow, htS, huS, one_mul]
    calc
      _ = (a ^ 2 + b ^ 2) * (q ^ 2 + r ^ 2) := by ring
      _ = S ^ 2 := by rw [hr₂, add_sub_cancel, pow_two S]
  refine ⟨t, u, ht, ?_, hu, hunit, ?_, htS⟩
  · apply (sq_le_sq₀ ht.le zero_le_one).mp
    linarith only [hunit, sq_nonneg u]
  · apply (mul_left_inj' hs.ne').mp
    calc
      _ = (t * S) * a + (u * S) * b := by ring
      _ = q * S := by rw [htS, huS]; dsimp [S]; ring

/-- The threshold is both necessary and sufficient in the scalar row
model. This does not assert realization by a microscopic channel. -/
theorem rowFeasible_iff {a b q δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbq : b < q) (hqs : q ≤ Real.sqrt (a ^ 2 + b ^ 2)) :
    (∃ t u : ℝ, 0 ≤ t ∧ t ≤ δ ∧ 0 ≤ u ∧ t ^ 2 + u ^ 2 = 1 ∧ q ≤ t * a + u * b) ↔
      a * q - b * Real.sqrt (a ^ 2 + b ^ 2 - q ^ 2) ≤ δ * (a ^ 2 + b ^ 2) := by
  constructor
  · rintro ⟨t, u, _, hd, _, h, hrow⟩
    exact (inverseBound ha hb hd h (hb.trans hbq.le) le_rfl hrow).2
  · intro hδ
    obtain ⟨t, u, ht, _, hu, h, hrow, hvalue⟩ := equalityRow ha hb hbq hqs
    have hs := Real.sqrt_pos.mp (lt_of_lt_of_le (lt_of_le_of_lt hb hbq) hqs)
    exact ⟨t, u, ht.le, (mul_le_mul_iff_left₀ hs).mp (hvalue.trans_le hδ),
      hu, h, hrow.ge⟩

/-- If the sum of two tested packets has squared norm `N` and the
decomposition loses at most `ρ`, the parallelogram identity transfers
their two bounds to the sum. -/
theorem twoParents {gp gm gSum gDiff ε X Y N ρ : ℝ} (hε : 0 ≤ ε) (hρ : ρ < 1)
    (hp : gp ≤ ε * X) (hm : gm ≤ ε * Y)
    (hpar : gSum + gDiff = 2 * (gp + gm)) (hdiff : 0 ≤ gDiff)
    (hn : (1 - ρ) * (X + Y) ≤ N) :
    gSum ≤ 2 * ε * N / (1 - ρ) := by
  have hr := sub_pos.mpr hρ
  have hsum : gSum ≤ 2 * ε * (X + Y) := by
    linarith only [hp, hm, hpar, hdiff]
  apply (le_div_iff₀ hr).mpr
  calc
    _ ≤ 2 * ε * (X + Y) * (1 - ρ) := mul_le_mul_of_nonneg_right hsum hr.le
    _ = 2 * ε * ((1 - ρ) * (X + Y)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (mul_nonneg (by norm_num) hε)

end AreaAlgebra.Transfer
