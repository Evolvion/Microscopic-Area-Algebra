import AreaAlgebra.CurrentPairs

/-!
# Comparing compressed and free stress vectors

The measured stress and the free reference stress can lie in different
inner product spaces. Only the reference stress must lie in the closed
span of its single and pair probes. We compare the norms directly from
the Gram matrix and first derivatives, with no projected stress vectors
as inputs. The spaces may be incomplete invariant domains.
-/

open Filter Topology Set
namespace AreaAlgebra.CurrentTransfer

variable {H K F I : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Lift a finite combination of reference probes, preserving its pairing
with every pair of vectors that agree on corresponding probes. -/
theorem liftSpan {x : I → H} {y : I → K} {v : K}
    (hv : v ∈ Submodule.span ℂ (range y)) :
    ∃ u : H, ∀ t : H, ∀ s : K, (∀ i, inner ℂ t (x i) = inner ℂ s (y i)) →
      inner ℂ t u = inner ℂ s v := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    exact ⟨x i, fun _ _ h ↦ h i⟩
  | zero => exact ⟨0, fun _ _ _ ↦ by rw [inner_zero_right, inner_zero_right]⟩
  | add v w _ _ hv hw =>
    obtain ⟨a,ha⟩ := hv
    obtain ⟨b,hb⟩ := hw
    exact ⟨a+b, fun t s h ↦ by rw [inner_add_right, inner_add_right, ha t s h, hb t s h]⟩
  | smul c v _ hv =>
    obtain ⟨a,ha⟩ := hv
    exact ⟨c • a, fun t s h ↦ by rw [inner_smul_right, inner_smul_right, ha t s h]⟩

/-- Equality of the two Gram matrices makes the lift norm preserving.
Use it first on the finite span and pass only the scalar bound to the
closure, so neither space needs to be complete. -/
theorem normTransfer {x : I → H} {y : I → K} {t : H} {s : K}
    (gram : ∀ i j, inner ℂ (x i) (x j) = inner ℂ (y i) (y j))
    (total : s ∈ closure (↑(Submodule.span ℂ (range y)) : Set K))
    (jets : ∀ i, inner ℂ t (x i) = inner ℂ s (y i)) : ‖s‖ ≤ ‖t‖ := by
  have hc : IsClosed {v : K | ‖inner ℂ s v‖ ≤ ‖t‖ * ‖v‖} :=
    isClosed_le (continuous_const.inner continuous_id).norm
      (continuous_const.mul continuous_id.norm)
  have bound : ‖inner ℂ s s‖ ≤ ‖t‖ * ‖s‖ := by
    refine closure_minimal ?_ hc total
    intro v hv
    obtain ⟨u,hu⟩ := liftSpan (x := x) (y := y) hv
    have same : inner ℂ u u = inner ℂ v v := by
      apply hu u v
      intro i
      rw [← inner_conj_symm u, ← inner_conj_symm v, hu _ _ (gram i)]
    have eqnorm : ‖u‖ = ‖v‖ := by
      apply (sq_eq_sq₀ (norm_nonneg u) (norm_nonneg v)).mp
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), same]
    change ‖inner ℂ s v‖ ≤ ‖t‖ * ‖v‖
    rw [← hu t s jets, ← eqnorm]
    exact norm_inner_le_norm t u
  rcases (norm_nonneg s).eq_or_lt with hz | hp
  · rw [← hz]
    exact norm_nonneg t
  apply (mul_le_mul_iff_left₀ hp).mp
  simpa [inner_self_eq_norm_sq_to_K, pow_two] using bound

/-- Creation and annihilation operators on a common invariant domain. -/
structure Field (F H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  Ω : H
  C : F → Module.End ℂ H
  A : F → Module.End ℂ H
  vac : ∀ f, A f Ω = 0
  adj : ∀ f x y, inner ℂ (C f x) y = inner ℂ x (A f y)
  ccr : ∀ f g v, A f (C g v) = C g (A f v) + inner ℂ (C f Ω) (C g Ω) • v

/-- Single and ordered pair probes in the stress calculation. -/
def Field.probe (p : Field F H) : F ⊕ (F × F) → H
  | .inl f => p.C f p.Ω
  | .inr (f,g) => p.C f (p.C g p.Ω)

variable {p : Field F H} {q : Field F K}

/-- Two-point agreement suffices for the entire single and pair Gram matrix. -/
theorem probeGram
    (two : ∀ f g, inner ℂ (p.C f p.Ω) (p.C g p.Ω) =
      inner ℂ (q.C f q.Ω) (q.C g q.Ω)) (i j : F ⊕ (F × F)) :
    inner ℂ (p.probe i) (p.probe j) = inner ℂ (q.probe i) (q.probe j) := by
  have mixed (r : Field F H) := CurrentPairs.orthogonal r.vac r.adj r.ccr
  have mixed' (r : Field F K) := CurrentPairs.orthogonal r.vac r.adj r.ccr
  rcases i with f | ⟨f,g⟩ <;> rcases j with k | ⟨k,l⟩
  · exact two f k
  · rw [Field.probe, Field.probe, Field.probe, Field.probe, mixed, mixed']
  · rw [← inner_conj_symm (p.probe _), ← inner_conj_symm (q.probe _)]
    rw [Field.probe, Field.probe, Field.probe, Field.probe, mixed, mixed']
  · simp only [Field.probe, CurrentPairs.wick p.vac p.adj p.ccr,
      CurrentPairs.wick q.vac q.adj q.ccr, two]

/-- Move the annihilator across a fixed test vector. On the difference
between a varying test vector and its limit, bounded annihilator
quotients suffice. No derivative of the annihilated vector is needed. -/
theorem Field.quotient (p : Field F H) {u v : ℕ → H} {c : ℕ → ℂ}
    {t b : H} (f : F)
    (ht : Tendsto (fun n ↦ c n • (u n - p.Ω)) atTop (𝓝 t))
    (ha : ∃ M : ℝ, ∀ n : ℕ, ‖c n • p.A f (u n)‖ ≤ M)
    (hb : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun n ↦ inner ℂ (c n • p.A f (u n)) (v n)) atTop
      (𝓝 (inner ℂ t (p.C f b))) := by
  obtain ⟨M,hM⟩ := ha
  have fixed : Tendsto (fun n ↦ inner ℂ (c n • p.A f (u n)) b) atTop
      (𝓝 (inner ℂ t (p.C f b))) := by
    refine (ht.inner (tendsto_const_nhds (x := p.C f b))).congr'
      (Eventually.of_forall fun n ↦ ?_)
    dsimp only
    rw [← inner_conj_symm _ (p.C f b), p.adj, map_smul, map_sub, p.vac, sub_zero,
      inner_conj_symm]
  have error : Tendsto (fun n ↦ inner ℂ (c n • p.A f (u n)) (v n - b)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n ↦ M * ‖v n - b‖)
      (fun n ↦ (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _))) ?_
    simpa using (hb.sub (tendsto_const_nhds (x := b))).norm.const_mul M
  simpa only [inner_sub_right, sub_add_cancel, zero_add] using error.add fixed

/-- Equal finite-time tests force equal stress pairings. The same inverse
time step scales both state differences and both annihilated states. -/
theorem matchLimits {u v : ℕ → H} {w z : ℕ → K} {c : ℕ → ℂ} {t b : H} {s e : K}
    (f : F)
    (ht : Tendsto (fun n ↦ c n • (u n - p.Ω)) atTop (𝓝 t))
    (ha : ∃ M : ℝ, ∀ n : ℕ, ‖c n • p.A f (u n)‖ ≤ M)
    (hb : Tendsto v atTop (𝓝 b))
    (hs : Tendsto (fun n ↦ c n • (w n - q.Ω)) atTop (𝓝 s))
    (hd : ∃ M : ℝ, ∀ n : ℕ, ‖c n • q.A f (w n)‖ ≤ M)
    (he : Tendsto z atTop (𝓝 e))
    (same : ∀ n, inner ℂ (p.A f (u n)) (v n) = inner ℂ (q.A f (w n)) (z n)) :
    inner ℂ t (p.C f b) = inner ℂ s (q.C f e) := by
  apply tendsto_nhds_unique (p.quotient f ht ha hb)
  refine (q.quotient f hs hd he).congr' (Eventually.of_forall fun n ↦ ?_)
  simp only [inner_smul_left, same]

/-- The free reference stress belongs to the closed probe span. No
projection or span assumption is needed on the compressed side. -/
theorem saturation {t : H} {s : K} {η t₀ N : ℝ}
    (hη : 0 < η) (hmax : η ≤ 1) (hl : 0 < t₀) (hN : 0 < N)
    (two : ∀ f g, inner ℂ (p.C f p.Ω) (p.C g p.Ω) =
      inner ℂ (q.C f q.Ω) (q.C g q.Ω))
    (total : s ∈ closure (↑(Submodule.span ℂ (range q.probe)) : Set K))
    (jets : ∀ i, inner ℂ t (p.probe i) = inner ℂ s (q.probe i))
    (tn : ‖t‖^2 = (1 + 12*t₀^2)*N) (sn : ‖s‖^2 = (1 + 12*t₀^2/η)*N) :
    η = 1 := by
  have hlift := normTransfer (probeGram two) total jets
  have h := (sq_le_sq₀ (norm_nonneg s) (norm_nonneg t)).mpr hlift
  rw [sn, tn] at h
  have h' := le_of_add_le_add_left ((mul_le_mul_iff_left₀ hN).mp h)
  refine le_antisymm hmax ((mul_le_mul_iff_right₀ (show 0 < 12*t₀^2 by positivity)).mp ?_)
  rw [mul_one]
  exact (div_le_iff₀ hη).mp h'

end AreaAlgebra.CurrentTransfer
