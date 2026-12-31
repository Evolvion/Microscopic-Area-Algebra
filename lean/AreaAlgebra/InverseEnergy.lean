import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low translation energies in a vacuum module

The Virasoro commutator and mutual adjoints on rotation levels are
analytic inputs. Starting with no level one, successive bounds on the
squared raising norm grow by at most twice the new level. The adjacent
matrix estimate, finite quadratic form and its dual are proved here.
The passage from a core to the spectral inverse is in the paper.
-/

open Finset

namespace AreaAlgebra.InverseEnergy

/-- Encode the missing level by setting the first squared norm to zero. -/
theorem raising {b : ℕ → ℝ} (hb : b 1 = 0)
    (step : ∀ n : ℕ, 1 ≤ n → b (n+1) ≤ b n + 2*((n:ℝ)+1)) (i : ℕ) :
    b (i+1) ≤ ((i:ℝ)+1)*((i:ℝ)+2)-2 := by
  induction i with
  | zero => norm_num [hb]
  | succ i ih =>
    have h := step (i+1) (by omega)
    push_cast at h ⊢
    linarith

/-- For levels n and n+1, a and b are the squared masses and w the
real part of the off-diagonal matrix element with either sign. -/
theorem adjacent {a b w n : ℝ} (hn : 1 ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : w^2 ≤ (n*(n+1)-2)*a*b) :
    a/n + ((n-1)*a/2 - n*b/2) ≤ n*a-w := by
  have hn' : 0 < n := by linarith
  let u := (n*(n+1)-2)*a/n
  have hu : 0 ≤ u := div_nonneg
    (mul_nonneg (by nlinarith only [hn]) ha) hn'.le
  have he : u*(n*b) = (n*(n+1)-2)*a*b := by unfold u; field_simp
  have hs : 2*w ≤ u + n*b := by
    rcases le_total w 0 with h|h
    · linarith only [h, hu, mul_nonneg hn'.le hb]
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [sq_nonneg (u-n*b), hw.trans_eq he.symm]
  have hform : u = (n+1)*a-2*(a/n) := by unfold u; field_simp
  linarith only [hs,hform]

/-- Index i stands for level i+1. A finite vector has zero mass at the
extra level N+1, so that the boundary term in the sum cancels. -/
theorem finiteEnergy {a w : ℕ → ℝ} {N : ℕ} (ha : ∀ i, 0 ≤ a i) (hN : a N = 0)
    (hw : ∀ i < N, (w i)^2 ≤ (((i:ℝ)+1)*((i:ℝ)+2)-2)*a i*a (i+1)) :
    ∑ i ∈ range N, a i/((i:ℝ)+1) ≤ ∑ i ∈ range N, (((i:ℝ)+1)*a i - w i) := by
  let F (i : ℕ) := (i:ℝ)*a i/2
  have ht := sum_range_sub' F N
  have ht' : F 0 - F N = 0 := by simp [F, hN]
  have he : ∑ i ∈ range N, (a i/((i:ℝ)+1) + (F i-F (i+1))) ≤
      ∑ i ∈ range N, (((i:ℝ)+1)*a i - w i) := by
    refine sum_le_sum fun i hi ↦ ?_
    have h := adjacent (n := (i:ℝ)+1) (w := w i)
      (by simp) (ha i) (ha (i+1)) (by
        rw [show (i:ℝ)+1+1 = (i:ℝ)+2 by ring]
        exact hw i (mem_range.mp hi))
    simp [F] at h ⊢
    exact h
  rwa [sum_add_distrib, ht, ht', add_zero] at he

/-- Test the finite energy bound against any vector with rotation
masses z. The scalar r i is the real pairing on level i+1. -/
theorem dual {a w z r : ℕ → ℝ} {N : ℕ}
    (ha : ∀ i, 0 ≤ a i) (hN : a N = 0) (hz : ∀ i, 0 ≤ z i)
    (hw : ∀ i < N, (w i)^2 ≤ (((i:ℝ)+1)*((i:ℝ)+2)-2)*a i*a (i+1))
    (hr : ∀ i < N, (r i)^2 ≤ z i*a i) :
    (∑ i ∈ range N, r i)^2 ≤
      (∑ i ∈ range N, ((i:ℝ)+1)*z i) * ∑ i ∈ range N, (((i:ℝ)+1)*a i-w i) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (finiteEnergy ha hN hw)
    (sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (hz i)))
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ ↦ mul_nonneg (by positivity) (hz i))
    (fun i _ ↦ div_nonneg (ha i) (by positivity)) fun i hi ↦ ?_
  apply (hr i (mem_range.mp hi)).trans_eq
  have hn : 0 < (i:ℝ)+1 := by positivity
  field_simp

/-- The witness scales at least as c², and each form cost at most as c².
The scaled projection norm is then bounded on both sides. -/
theorem centralBounds {B c W D k K M : ℝ} (hc : 0 < c) (hk : 0 < k)
    (hK : 0 < K) (hB : 0 ≤ B)
    (hw : W ≤ K*c^2) (hd : k*c^2 ≤ |D|) (hdual : D^2 ≤ 4*B*W)
    (hu : B ≤ M*c^2) :
    k^2/(4*K) ≤ B/c^2 ∧ B/c^2 ≤ M := by
  refine ⟨?_, (div_le_iff₀ (by positivity)).mpr hu⟩
  have h := (sq_le_sq₀ (by positivity) (abs_nonneg D)).mpr hd
  rw [sq_abs] at h
  have h' := (h.trans hdual).trans (mul_le_mul_of_nonneg_left hw
    (show 0 ≤ 4*B by positivity))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < c^2 by positivity)
  linarith only [h']

end AreaAlgebra.InverseEnergy
