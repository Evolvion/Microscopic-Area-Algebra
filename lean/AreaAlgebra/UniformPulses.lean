import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform calibration of a family of pulses

Each test is normalized by its own signal or by the linear response
norm. The family can be infinite. The input u is the minimum norm
solution of the exact tests in the local energy completion. We derive
the vanishing-tolerance limit for bounded realizations, without assuming
that exact equality is attained by any one of them.
-/

open Filter Topology Set

namespace AreaAlgebra.UniformPulses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Fits (P : Set H) (u x : H) (e : ℝ) : Prop :=
  ∀ p ∈ P, |inner ℝ p (x-u)| ≤ e

def costs (P : Set H) (u : H) (R : H → ℝ → Prop) (e : ℝ) : Set ℝ :=
  {χ | ∃ x, R x χ ∧ Fits P u x e}

/-- It suffices that every invisible direction is orthogonal to u. -/
theorem visible [CompleteSpace H] {P : Set H} {u : H}
    (separate : ∀ x : H, (∀ p ∈ P, inner ℝ p x = 0) → inner ℝ u x = 0) :
    u ∈ closure (↑(Submodule.span ℝ P) : Set H) := by
  rw [← Submodule.topologicalClosure_coe, ← Submodule.orthogonal_orthogonal_eq_closure]
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro x hx
  exact separate x (fun p hp ↦ (Submodule.mem_orthogonal _ _).mp hx p
    (Submodule.subset_span hp))

/-- The factor on the tolerance may depend on the chosen finite test. -/
theorem finiteTest {P : Set H} {y : H} (hy : y ∈ Submodule.span ℝ P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u x e, Fits P u x e → |inner ℝ y (x-u)| ≤ C*e := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    refine ⟨1, by norm_num, fun u x e h ↦ ?_⟩
    rw [one_mul]
    exact h z hz
  | zero =>
    exact ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩
  | add z w _ _ hz hw =>
    obtain ⟨A,ha,za⟩ := hz
    obtain ⟨B,hb,wb⟩ := hw
    refine ⟨A+B, add_nonneg ha hb, fun u x e h ↦ ?_⟩
    rw [inner_add_left, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (za u x e h) (wb u x e h))
  | smul a z _ hz =>
    obtain ⟨A,ha,za⟩ := hz
    refine ⟨|a| * A, by positivity, fun u x e h ↦ ?_⟩
    rw [real_inner_smul_left, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (za u x e h) (abs_nonneg a)

/-- This provides both a lower bound and stability of the optimum. -/
theorem excess {u x y : H} {t : ℝ} (ht : |inner ℝ y (x-u)| ≤ t) :
    ‖u‖^2 + ‖x-u‖^2/2 ≤ ‖x‖^2 + 2*t + 2*‖u-y‖^2 := by
  have hc := (abs_le.mp (abs_real_inner_le_norm (u-y) (x-u))).1
  rw [inner_sub_left] at hc
  have he : ‖x‖^2 = ‖u‖^2 + 2*inner ℝ u (x-u) + ‖x-u‖^2 :=
    by simpa using norm_add_sq_real u (x-u)
  nlinarith only [he, hc, (abs_le.mp ht).1, sq_nonneg (‖x-u‖-2*‖u-y‖)]

theorem exactMinimum {P : Set H} {u x : H}
    (hu : u ∈ closure (↑(Submodule.span ℝ P) : Set H)) (hx : Fits P u x 0) :
    ‖x‖^2 = ‖u‖^2 + ‖x-u‖^2 := by
  have hz : inner ℝ u (x-u) = 0 := by
    have hc : IsClosed {z : H | inner ℝ z (x-u) = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    refine (closure_minimal (s := (↑(Submodule.span ℝ P) : Set H)) ?_ hc) hu
    intro z hz
    obtain ⟨C,_,hb⟩ := finiteTest (P := P) (y := z) hz
    have he := hb u x 0 hx
    simpa using he
  simpa [hz] using norm_add_sq_real u (x-u)

theorem fitsNear {P : Set H} {u x : H} {M e : ℝ}
    (hm : ∀ p ∈ P, ‖p‖ ≤ M) (hx : M*‖x-u‖ ≤ e) : Fits P u x e := by
  intro p hp
  exact (abs_real_inner_le_norm p _).trans
    ((mul_le_mul_of_nonneg_right (hm p hp) (norm_nonneg _)).trans hx)

/-- Physical readouts are represented by their energy vector and slope.
Density is needed only at the specified target. -/
theorem limit {P : Set H} {u : H} (R : H → ℝ → Prop)
    (bound : ∀ x χ, R x χ → ‖x‖^2 ≤ χ)
    (dense : ∀ δ : ℝ, 0 < δ → ∃ x, ‖x-u‖ < δ ∧ R x (‖x‖^2))
    (hu : u ∈ closure (↑(Submodule.span ℝ P) : Set H))
    {M : ℝ} (hm : 0 < M) (tests : ∀ p ∈ P, ‖p‖ ≤ M) :
    Tendsto (fun e ↦ sInf (costs P u R e)) (𝓝[>] 0) (𝓝 (‖u‖^2)) := by
  have feasible (e : ℝ) (he : 0 < e) : (costs P u R e).Nonempty := by
    obtain ⟨x,hx,hr⟩ := dense (e/M) (by positivity)
    rw [lt_div_iff₀ hm, mul_comm] at hx
    exact ⟨_,x,hr,fitsNear tests hx.le⟩
  have bounded (e : ℝ) : BddBelow (costs P u R e) := by
    refine ⟨0,fun c h ↦ ?_⟩
    obtain ⟨x,hr,_⟩ := h
    exact (sq_nonneg _).trans (bound x c hr)
  apply tendsto_order.mpr
  constructor
  · intro l hl
    have hpos : 0 < (‖u‖^2-l)/4 := by linarith
    obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hu _
      (Real.sqrt_pos.mpr hpos)
    rw [dist_eq_norm] at hd
    have hs := pow_lt_pow_left₀ hd (norm_nonneg _) (by decide : 2 ≠ 0)
    rw [Real.sq_sqrt hpos.le] at hs
    obtain ⟨C,hC,hb⟩ := finiteTest (P := P) (y := y) hy
    have he : l < ‖u‖^2 - 2*0 - 2*‖u-y‖^2 := by linarith only [hs,hpos]
    have hc : Continuous (fun e : ℝ ↦ ‖u‖^2 - 2*(C*e) - 2*‖u-y‖^2) := by fun_prop
    have ht := hc.continuousWithinAt (x := 0) (s := Ioi 0)
    have hgt := ht.eventually (lt_mem_nhds (show l < ‖u‖^2 - 2*(C*0) - 2*‖u-y‖^2 by
      simpa using he))
    filter_upwards [self_mem_nhdsWithin, hgt] with e he' h
    refine lt_of_lt_of_le h (le_csInf (feasible e he') ?_)
    rintro χ ⟨x,hr,hf⟩
    linarith only [excess (hb u x e hf), bound x χ hr, sq_nonneg ‖x-u‖]
  · intro b hb
    have hcont : Continuous (fun x : H ↦ ‖x‖^2) := continuous_norm.pow 2
    obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp
      (hcont.continuousAt (x := u) (gt_mem_nhds hb))
    filter_upwards [self_mem_nhdsWithin] with e he
    have he' : 0 < e := he
    obtain ⟨x,hx,hr⟩ := dense (min δ (e/M)) (by positivity)
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx
    rw [lt_div_iff₀ hm, mul_comm] at h₂
    have hg : ‖x‖^2 < b := hd (by simpa [Metric.mem_ball, dist_eq_norm] using h₁ :
        x ∈ Metric.ball u δ)
    exact lt_of_le_of_lt (csInf_le (bounded e) ⟨x,hr,fitsNear tests h₂.le⟩) hg

end AreaAlgebra.UniformPulses
