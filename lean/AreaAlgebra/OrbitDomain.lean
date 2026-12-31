import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Limits on a common dense set of vectors

Strong convergence here means convergence individually on the specified
vectors. No uniform operator norm bound is required. The projection
comparison used to complete the partial isometry in the algebra is a
separate operator-algebra input.
-/

open Filter Topology Set
namespace AreaAlgebra.OrbitDomain

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {A : ℕ → H →L[ℂ] H}

theorem unique {x y z : H} (hy : Tendsto (fun n ↦ A n x) atTop (𝓝 y))
    (hz : Tendsto (fun n ↦ A n x) atTop (𝓝 z)) : y = z :=
  tendsto_nhds_unique hy hz

theorem symmetry (sym : ∀ n, (A n).toLinearMap.IsSymmetric)
    {x y u v : H} (hx : Tendsto (fun n ↦ A n x) atTop (𝓝 y))
    (hu : Tendsto (fun n ↦ A n u) atTop (𝓝 v)) :
    inner ℂ y u = inner ℂ x v := by
  refine tendsto_nhds_unique (hx.inner tendsto_const_nhds) ?_
  exact (tendsto_const_nhds.inner hu).congr'
    (Eventually.of_forall fun n ↦ (sym n x u).symm)

theorem commutant {B : H →L[ℂ] H} (comm : ∀ n x, A n (B x) = B (A n x))
    {x y : H} (hx : Tendsto (fun n ↦ A n x) atTop (𝓝 y)) :
    Tendsto (fun n ↦ A n (B x)) atTop (𝓝 (B y)) := by
  exact ((B.continuous.tendsto y).comp hx).congr'
    (Eventually.of_forall fun n ↦ (comm n x).symm)

/-- Linearity gives convergence on the span, including finite sums of
products of commutant operators with orbit states. -/
theorem onSpan {D : Set H}
    (conv : ∀ x ∈ D, ∃ y, Tendsto (fun n ↦ A n x) atTop (𝓝 y))
    {u : H} (hu : u ∈ Submodule.span ℂ D) :
    ∃ v, Tendsto (fun n ↦ A n u) atTop (𝓝 v) := by
  induction hu using Submodule.span_induction with
  | mem x hx => exact conv x hx
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨v,hv⟩ := hx
    obtain ⟨w,hw⟩ := hy
    exact ⟨v+w, by simpa only [map_add] using hv.add hw⟩
  | smul a x _ hx =>
    obtain ⟨v,hv⟩ := hx
    exact ⟨a • v, by simpa only [map_smul] using hv.const_smul a⟩

/-- A symmetric graph with dense domain has no nonzero vertical vector
in its closure. -/
theorem closable {G : Set (H × H)}
    (dense : Dense (Prod.fst '' G))
    (sym : ∀ a ∈ G, ∀ b ∈ G, inner ℂ a.2 b.1 = inner ℂ a.1 b.2)
    {v : H} (hv : ((0:H),v) ∈ closure G) : v = 0 := by
  have hh : Prod.fst '' G ⊆ {x | inner ℂ v x = 0} := by
    rintro _ ⟨b,hb,rfl⟩
    have hc : IsClosed {a : H × H | inner ℂ a.2 b.1 = inner ℂ a.1 b.2} :=
      isClosed_eq (continuous_snd.inner continuous_const) (continuous_fst.inner continuous_const)
    have h := closure_minimal (s := G) (fun a ha ↦ sym a ha b hb) hc hv
    change inner ℂ v b.1 = inner ℂ 0 b.2 at h
    simpa using h
  have hz : IsClosed {x | inner ℂ v x = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  exact inner_self_eq_zero.mp (closure_minimal hh hz (dense v))

/-- The extension of a Cayley isometry cannot acquire an eigenvector at
one, because the range of I minus the isometry contains the dense
original domain up to a nonzero factor. -/
theorem noFixed (V : H ≃ₗᵢ[ℂ] H) {D : Set H} (dense : Dense D)
    (covers : ∀ x ∈ D, ∃ y, V (y + Complex.I • x) = y - Complex.I • x)
    {v : H} (fix : V v = v) : v = 0 := by
  have h : D ⊆ {x | inner ℂ v x = 0} := by
    intro x hx
    obtain ⟨y,hy⟩ := covers x hx
    have e := V.inner_map_map v (y + Complex.I • x)
    rw [fix, hy, inner_sub_right, inner_add_right, inner_smul_right] at e
    change inner ℂ v x = 0
    apply (mul_eq_zero.mp (show Complex.I * inner ℂ v x = 0 from ?_)).resolve_left
      Complex.I_ne_zero
    linear_combination -e/2
  have hc : IsClosed {x | inner ℂ v x = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  exact inner_self_eq_zero.mp (closure_minimal h hc (dense v))

/-- A vacuum vector determines the action of any symmetric affiliated
realization wherever that action is defined. The test vectors T Ω run
over a dense commutant orbit. -/
theorem determined {C : Set (H →L[ℂ] H)} {Ω a x y z : H}
    (dense : Dense ((fun T : H →L[ℂ] H ↦ T Ω) '' C))
    (hy : ∀ T ∈ C, inner ℂ (T Ω) y = inner ℂ (T a) x)
    (hz : ∀ T ∈ C, inner ℂ (T Ω) z = inner ℂ (T a) x) :
    y = z := by
  have hc : IsClosed {v | inner ℂ v (y-z) = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have h : ((fun T : H →L[ℂ] H ↦ T Ω) '' C) ⊆ {v | inner ℂ v (y-z) = 0} := by
    rintro _ ⟨T,ht,rfl⟩
    change inner ℂ (T Ω) (y-z) = 0
    rw [inner_sub_right, hy T ht, hz T ht, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (closure_minimal h hc (dense (y-z))))

/-- Symmetry and commutation transfer a strong vacuum limit to the
matrix elements that determine the action. -/
theorem actionPairing {Ω a x y : H} {T : H →L[ℂ] H}
    (sym : ∀ n, (A n).toLinearMap.IsSymmetric)
    (comm : ∀ n u, A n (T u) = T (A n u))
    (vac : Tendsto (fun n ↦ A n Ω) atTop (𝓝 a))
    (state : Tendsto (fun n ↦ A n x) atTop (𝓝 y)) :
    inner ℂ (T Ω) y = inner ℂ (T a) x :=
  (symmetry sym (commutant comm vac) state).symm

/-- Under a common norm bound it suffices to test a dense set in the
vacuum. The adjoint of T moves any orbit state into that probe space
up to an arbitrarily small error. -/
theorem testBound [CompleteSpace H] {Ω a x : H} {M : ℝ} {D : Set H}
    (bound : ∀ n, ‖A n‖ ≤ M) (dense : Dense D)
    (tests : ∀ p ∈ D, Tendsto (fun n ↦ inner ℂ (A n Ω) p) atTop (𝓝 (inner ℂ a p)))
    (sym : ∀ n, (A n).toLinearMap.IsSymmetric)
    (T : H →L[ℂ] H) (comm : ∀ n u, A n (T u) = T (A n u)) :
    ‖inner ℂ (T a) x‖ ≤ ‖T Ω‖ * (M * ‖x‖) := by
  let q := T.adjoint x
  let R := ‖T Ω‖ * (M * ‖x‖)
  have hc : IsClosed {p | ‖inner ℂ a p‖ ≤ R + M * ‖Ω‖ * ‖p-q‖} :=
    isClosed_le (continuous_const.inner continuous_id).norm
      (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const).norm))
  have hd : D ⊆ {p | ‖inner ℂ a p‖ ≤ R + M * ‖Ω‖ * ‖p-q‖} := by
    intro p hp
    refine le_of_tendsto (tests p hp).norm (Eventually.of_forall fun n ↦ ?_)
    have e : inner ℂ (A n Ω) q = inner ℂ (T Ω) (A n x) := by
      unfold q
      rw [T.adjoint_inner_right, ← comm]
      exact sym n (T Ω) x
    have B (z : H) : ‖A n z‖ ≤ M * ‖z‖ :=
      (A n).le_of_opNorm_le (bound n) z
    calc
      ‖inner ℂ (A n Ω) p‖ = ‖inner ℂ (A n Ω) q + inner ℂ (A n Ω) (p-q)‖ := by
        rw [← inner_add_right, add_sub_cancel]
      _ ≤ ‖inner ℂ (A n Ω) q‖ + ‖inner ℂ (A n Ω) (p-q)‖ := norm_add_le _ _
      _ ≤ R + M * ‖Ω‖ * ‖p-q‖ := by
        rw [e]
        exact add_le_add
          ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (B x) (norm_nonneg _)))
          ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (B Ω) (norm_nonneg _)))
  have h : ‖inner ℂ a q‖ ≤ R + M * ‖Ω‖ * ‖q-q‖ := closure_minimal hd hc (dense q)
  simpa only [q, R, sub_self, norm_zero, mul_zero, add_zero, T.adjoint_inner_right] using h

/-- An orbit state with action exceeding M excludes even a bounded
subsequence with norm at most M and the required derivative limits.
No convergence of A n on this state is assumed. -/
theorem rangeObstruction [CompleteSpace H] {Ω a x y : H} {M : ℝ} {D : Set H}
    {C : Set (H →L[ℂ] H)} (dense : Dense D)
    (cyclic : Dense ((fun T : H →L[ℂ] H ↦ T Ω) '' C))
    (tests : ∀ p ∈ D, Tendsto (fun n ↦ inner ℂ (A n Ω) p) atTop (𝓝 (inner ℂ a p)))
    (sym : ∀ n, (A n).toLinearMap.IsSymmetric)
    (comm : ∀ T ∈ C, ∀ n u, A n (T u) = T (A n u))
    (action : ∀ T ∈ C, inner ℂ (T Ω) y = inner ℂ (T a) x)
    (large : M * ‖x‖ < ‖y‖) (hM : 0 ≤ M) :
    ¬∀ n, ‖A n‖ ≤ M := by
  intro bound
  have hc : IsClosed {v | ‖inner ℂ v y‖ ≤ ‖v‖ * (M * ‖x‖)} :=
    isClosed_le (continuous_id.inner continuous_const).norm
      (continuous_id.norm.mul continuous_const)
  have h : ((fun T : H →L[ℂ] H ↦ T Ω) '' C) ⊆ {v | ‖inner ℂ v y‖ ≤ ‖v‖ * (M * ‖x‖)} := by
    rintro _ ⟨T,ht,rfl⟩
    change ‖inner ℂ (T Ω) y‖ ≤ ‖T Ω‖ * (M * ‖x‖)
    rw [action T ht]
    exact testBound bound dense tests sym T (comm T ht)
  have hy : ‖inner ℂ y y‖ ≤ ‖y‖ * (M * ‖x‖) := closure_minimal h hc (cyclic y)
  rw [← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm] at hy
  exact (not_lt_of_ge hy) (mul_lt_mul_of_pos_left large
    (lt_of_le_of_lt (mul_nonneg hM (norm_nonneg _)) large))

/-- An unbounded family of prescribed actions forces the norms of the
centered approximants to tend to infinity, already for vacuum probes. -/
theorem normsDiverge [CompleteSpace H] {Ω a : H} {D : Set H}
    {C : Set (H →L[ℂ] H)} (dense : Dense D)
    (cyclic : Dense ((fun T : H →L[ℂ] H ↦ T Ω) '' C))
    (tests : ∀ p ∈ D, Tendsto (fun n ↦ inner ℂ (A n Ω) p) atTop (𝓝 (inner ℂ a p)))
    (sym : ∀ n, (A n).toLinearMap.IsSymmetric)
    (comm : ∀ T ∈ C, ∀ n u, A n (T u) = T (A n u))
    (targets : ∀ M : ℝ, 0 ≤ M → ∃ x y : H, M * ‖x‖ < ‖y‖ ∧
      ∀ T ∈ C, inner ℂ (T Ω) y = inner ℂ (T a) x) :
    Tendsto (fun n ↦ ‖A n‖) atTop atTop := by
  refine tendsto_atTop.2 fun M ↦ ?_
  by_cases hm : 0 ≤ M
  · obtain ⟨x,y,hlarge,hact⟩ := targets M hm
    by_contra hn
    have hf : ∃ᶠ n in atTop, ¬M ≤ ‖A n‖ := by
      simpa only [Filter.Frequently, not_not] using hn
    choose f hge hlt using frequently_atTop.1 hf
    have hf' : Tendsto f atTop atTop := tendsto_atTop_mono hge tendsto_id
    exact rangeObstruction (A := fun k ↦ A (f k)) dense cyclic
      (fun p hp ↦ (tests p hp).comp hf') (fun k ↦ sym (f k))
      (fun T ht k ↦ comm T ht (f k)) hact hlarge hm
      (fun k ↦ (lt_of_not_ge (hlt k)).le)
  · exact Eventually.of_forall fun n ↦ le_trans (le_of_not_ge hm) (norm_nonneg _)

end AreaAlgebra.OrbitDomain
