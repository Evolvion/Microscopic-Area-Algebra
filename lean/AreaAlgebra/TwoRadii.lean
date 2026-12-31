import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Sharp bounds for the matrix of the two concentric radii. The scalar a is
their radius ratio. The Hilbert-space argument works without padding either
column to a unit vector.
-/

namespace AreaAlgebra.TwoRadii

private theorem scaleBound (a c K : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hk : 0 ≤ K)
    (h₁ : a^2 ≤ K*(1-c^2)) (h₂ : 2 ≤ K*(1+c)) :
    4 ≤ (4-a^2)*K := by
  by_cases h : 2 ≤ K
  · have hh : 3 ≤ 4-a^2 := by nlinarith
    nlinarith only [h, mul_le_mul_of_nonneg_right hh hk]
  · have hall := mul_self_le_mul_self (by linarith : 0 ≤ 2-K)
      (by linarith : 2-K ≤ K*c)
    nlinarith only [hall, mul_le_mul_of_nonneg_right h₁ hk]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem test (x u : H) (K : ℝ) (h : ‖x‖^2 ≤ K) :
    (inner ℝ x u)^2 ≤ K*‖u‖^2 := by
  have hh := real_inner_mul_inner_self_le x u
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← sq] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))

/-- The factor cost lower bound for arbitrary real Hilbert spaces. -/
theorem correlatedLower (a K : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (x y u v : H) (hx : ‖x‖^2 ≤ K) (hy : ‖y‖^2 ≤ K)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hxu : inner ℝ x u = a) (hxv : inner ℝ x v = 0)
    (hyu : inner ℝ y u = 1) (hyv : inner ℝ y v = 1) :
    4 ≤ (4-a^2)*K := by
  have hk := le_trans (sq_nonneg _) hx
  have hu' : ‖u‖^2 ≤ 1 := by nlinarith [norm_nonneg u]
  have hv' : ‖v‖^2 ≤ 1 := by nlinarith [norm_nonneg v]
  let c := inner ℝ u v
  apply scaleBound a c K ha ha' hk
  · have hh := test x (u - c • v) K hx
    rw [inner_sub_right, real_inner_smul_right, hxu, hxv, mul_zero, sub_zero] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ hk)
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    change ‖u‖^2 - 2 * (c*c) + c^2 * ‖v‖^2 ≤ 1-c^2
    nlinarith only [hu', mul_le_mul_of_nonneg_left hv' (sq_nonneg c)]
  · have hh := test y (u+v) K hy
    rw [inner_add_right, hyu, hyv, norm_add_sq_real] at hh
    have hh' : ‖u‖^2 + 2 * inner ℝ u v + ‖v‖^2 ≤ 2*(1+c) := by
      unfold c
      linarith
    linarith [hh.trans (mul_le_mul_of_nonneg_left hh' hk)]
/-- Coordinates for two unit columns (c,±s) and rows (k,1),(l,0).
Both squared row norms attain the lower bound. -/
theorem correlatedWitness (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∃ c s k l : ℝ, c^2+s^2 = 1 ∧ k*c+s=a ∧ k*c-s=0 ∧ l*c=1 ∧
      (4-a^2)*(k^2+1)=4 ∧ (4-a^2)*l^2=4 := by
  let c := Real.sqrt (1-a^2/4)
  have hc : 0 < 1-a^2/4 := by nlinarith
  have hc' : 0 < c := Real.sqrt_pos.mpr hc
  have he : c^2 = 1-a^2/4 := Real.sq_sqrt hc.le
  refine ⟨c, a/2, a/(2*c), 1/c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
  · field_simp
    linear_combination (-4*a^2) * he
  · field_simp
    linarith

/-- Independent layers have cost at least 2/(2-a) for every split p. -/
theorem independentLower (a p K : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hp : 0 < p) (hp' : p < 1)
    (h₁ : a^2/p + (1-a)^2/(1-p) ≤ K) (h₂ : 1/(1-p) ≤ K) :
    2 ≤ (2-a)*K := by
  have h : 0 < 1-p := by linarith
  have h' : 0 < 2-a := by linarith
  by_cases hpa : a ≤ 2*p
  · have hb := (div_le_iff₀ h).mp h₂
    have hk : 0 ≤ K := le_trans (by positivity) h₂
    nlinarith [mul_le_mul_of_nonneg_right hpa hk]
  · have ht : 2/(2-a) ≤ a^2/p + (1-a)^2/(1-p) := by
      field_simp
      have he : 0 ≤ a-2*p := by linarith
      have hf : 0 ≤ 2*a-a^2-p := by nlinarith
      nlinarith only [mul_nonneg he hf]
    simpa [mul_comm] using (div_le_iff₀ h').mp (ht.trans h₁)

/-- The allocation p=a/2 equalizes the two worst shell limits. -/
theorem independentWitness (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
    a^2/(a/2)+(1-a)^2/(1-a/2)=2/(2-a) ∧ 1/(1-a/2)=2/(2-a) := by
  have hx : 0 < 1-a/2 := by linarith
  have hy : 0 < 2-a := by linarith
  constructor <;> field_simp
  ring

end AreaAlgebra.TwoRadii
