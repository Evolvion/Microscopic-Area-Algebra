import AreaAlgebra.StressSeries
import AreaAlgebra.UniformPulses

/-!
# From orthogonal two-stress sectors to the minimum slope

H is the real local energy completion. The vector q is the prescribed
first response. Each y n combines the two chiralities at weight 4+2n.
From the single-weight norm formula, orthogonality and visibility of each
component the proof constructs the infinite target, identifies its exact
minimum, and takes the accuracy limit over bounded realizations.
-/

open Filter Topology Set Real
open AreaAlgebra.StressSeries AreaAlgebra.UniformPulses

namespace AreaAlgebra.PulseOptimum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Passing from angular energies to an actual vector in the completion. -/
theorem orthogonalSum {y : ℕ → H} {A : ℝ}
    (orth : ∀ i j, i ≠ j → inner ℝ (y i) (y j) = 0)
    (energy : HasSum (fun n ↦ ‖y n‖^2) A) :
    HasSum y (∑' n, y n) ∧ ‖∑' n, y n‖^2 = A := by
  let S := fun n ↦ Submodule.span ℝ ({y n} : Set H)
  let f : ∀ n, S n := fun n ↦ ⟨y n, Submodule.subset_span (mem_singleton _)⟩
  have ho : OrthogonalFamily ℝ (fun i ↦ ↥(S i)) (fun i ↦ (S i).subtypeₗᵢ) := by
    intro i j hij u v
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp u.property
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp v.property
    change inner ℝ (u:H) (v:H) = 0
    rw [← ha, ← hb, real_inner_smul_left, real_inner_smul_right, orth i j hij, mul_zero,
      mul_zero]
  have hs : Summable y := (ho.summable_iff_norm_sq_summable f).mpr energy.summable
  refine ⟨hs.hasSum, ?_⟩
  have hn := hs.hasSum.tendsto_sum_nat.norm.pow 2
  refine tendsto_nhds_unique hn ?_
  refine energy.tendsto_sum_nat.congr' (Eventually.of_forall fun n ↦ ?_)
  exact (ho.norm_sum f (Finset.range n)).symm

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem pairEnergy {c W : ℝ} (hc : 0 < c) {y : ℕ → H}
    (norms : ∀ n, ‖y n‖^2 =
      2*((1/8:ℝ)*(4*π/3*mass n)*W*(c/(c+ratio (weight n))))) :
    HasSum (fun n ↦ ‖y n‖^2) (π/3*W*correction c) := by
  simp_rw [norms]
  exact bothChannels hc W

omit [CompleteSpace H] in
theorem orthogonalLimit {y : ℕ → H} {s : H} (hs : HasSum y s)
    (x : H) (zero : ∀ i, inner ℝ (y i) x = 0) : inner ℝ s x = 0 := by
  have hc : Continuous (fun z : H ↦ inner ℝ z x) := continuous_id.inner continuous_const
  have ht := (hc.tendsto s).comp hs.tendsto_sum_nat
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards with n
  simp [sum_inner, zero]

/-- The responses are centered at the indicated sum. The two separation
hypotheses express uniqueness only on the indicated sectors. -/
theorem price {P : Set H} {q : H} {y : ℕ → H} {c W M : ℝ}
    (hc : 0 < c) (linear : ‖q‖^2 = π/3*c*W)
    (orth : ∀ i j, i ≠ j → inner ℝ (y i) (y j) = 0)
    (single : ∀ i, inner ℝ (y i) q = 0)
    (norms : ∀ n, ‖y n‖^2 = 2*((1/8:ℝ)*(4*π/3*mass n)*W*(c/(c+ratio (weight n)))))
    (separate : ∀ x : H, (∀ p ∈ P, inner ℝ p x = 0) →
      inner ℝ q x = 0 ∧ ∀ n, inner ℝ (y n) x = 0)
    (hm : 0 < M) (tests : ∀ p ∈ P, ‖p‖ ≤ M)
    (R : H → ℝ → Prop)
    (bound : ∀ x χ, R x χ → ‖x‖^2 ≤ χ)
    (dense : ∀ δ : ℝ, 0 < δ → ∃ x, ‖x - (q + ∑' n, y n)‖ < δ ∧ R x (‖x‖^2)) :
    let u := q + ∑' n, y n
    let B := π/3*(c+correction c)*W
    (∀ x, Fits P u x 0 → ‖x‖^2 = B + ‖x-u‖^2) ∧
    Tendsto (fun e ↦ sInf (costs P u R e)) (𝓝[>] 0) (𝓝 B) := by
  intro u B
  obtain ⟨hs,he⟩ := orthogonalSum orth (pairEnergy hc norms)
  have hn : ‖u‖^2 = B := by
    unfold u B
    rw [norm_add_sq_real, linear, he, real_inner_comm, orthogonalLimit hs q single]
    ring
  have hu : u ∈ closure (↑(Submodule.span ℝ P) : Set H) := by
    apply visible
    intro x hx
    obtain ⟨hq,hy⟩ := separate x hx
    rw [show u = q + ∑' n, y n from rfl, inner_add_left, hq, orthogonalLimit hs x hy, zero_add]
  rw [← hn]
  exact ⟨fun _ h ↦ exactMinimum hu h, UniformPulses.limit R bound dense hu hm tests⟩

end AreaAlgebra.PulseOptimum
