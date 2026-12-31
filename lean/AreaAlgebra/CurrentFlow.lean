import AreaAlgebra.CurrentTransfer

/-!
# Transported currents and stress probes

The affine current law supplies a common transported test and scalar
shift in two representations. Their orbits can take values in different
ambient Hilbert spaces. We prove that the two-point identity transfers
the scalar pairings, uniform difference-quotient bounds and continuity
of the creation probes. The unbounded generators act only on their
respective smooth domains.
-/

open Filter Topology Set
namespace AreaAlgebra.CurrentFlow

variable {F G H K B D : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D]

/-- At time n the label is the transported test and the logarithmic
shift. The two signs refer to a test and its complex conjugate. -/
structure Transport (F G : Type*) where
  pos : F → G
  neg : F → G
  create : ℕ → F → G × ℂ
  annihilate : ℕ → F → G × ℂ

/-- Embed the common domain in the ambient space for the flow. Only
the vacuum orbit and the tested field images must return to the domain. -/
structure Orbit (G H B : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] where
  i : H →ₗᵢ[ℂ] B
  V : ℕ → H →ₗᵢ[ℂ] B
  state : ℕ → H
  j : G → H
  strong : ∀ x, Tendsto (fun n ↦ V n x) atTop (𝓝 (i x))

noncomputable def Orbit.shift (o : Orbit G H B) (Ω : H) (z : G × ℂ) : H :=
  o.j z.1 + z.2 • Ω

/-- The state-convention transformation law, before using any CCR.
The same shifted tests must be used on both sides of the comparison. -/
structure Laws (l : Transport F G) (o : Orbit G H B)
    (Ω : H) (C A : F → Module.End ℂ H) : Prop where
  unit : inner ℂ Ω Ω = 1
  centered : ∀ g, inner ℂ Ω (o.j g) = 0
  create0 : ∀ f, C f Ω = o.j (l.pos f)
  annihilate0 : ∀ f, A f Ω = o.j (l.neg f)
  state : ∀ n, o.i (o.state n) = o.V n Ω
  create : ∀ n f, o.i (C f (o.state n)) = o.V n (o.shift Ω (l.create n f))
  annihilate : ∀ n f, o.i (A f (o.state n)) = o.V n (o.shift Ω (l.annihilate n f))

variable {o : Orbit G H B} {r : Orbit G K D} {l : Transport F G}
  {Ω : H} {C A : F → Module.End ℂ H} {Ψ : K} {C' A' : F → Module.End ℂ K}

theorem Laws.shiftGram (a : Laws l o Ω C A) (z w : G × ℂ) :
    inner ℂ (o.shift Ω z) (o.shift Ω w) =
      inner ℂ (o.j z.1) (o.j w.1) + star z.2 * w.2 := by
  have hz : inner ℂ (o.j z.1) Ω = 0 := by
    rw [← inner_conj_symm, a.centered, map_zero]
  simp only [Orbit.shift, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, a.unit, a.centered, hz, starRingEnd_apply,
    mul_one, mul_zero, add_zero, zero_add]
  rw [mul_comm w.2]

theorem Laws.single (a : Laws l o Ω C A) (f : F) (n : ℕ) :
    inner ℂ (A f (o.state n)) (o.state n) = star (l.annihilate n f).2 := by
  rw [← o.i.inner_map_map, a.annihilate, a.state, LinearIsometry.inner_map_map]
  have hz (g : G) : inner ℂ (o.j g) Ω = 0 := by
    rw [← inner_conj_symm, a.centered, map_zero]
  rw [Orbit.shift, inner_add_left, hz, inner_smul_left, a.unit, zero_add, mul_one]
  rfl

theorem Laws.pair (a : Laws l o Ω C A) (f g : F) (n : ℕ) :
    inner ℂ (A f (o.state n)) (C g (o.state n)) =
      inner ℂ (o.j (l.annihilate n f).1) (o.j (l.create n g).1) +
        star (l.annihilate n f).2 * (l.create n g).2 := by
  rw [← o.i.inner_map_map, a.annihilate, a.create, LinearIsometry.inner_map_map, a.shiftGram]

/-- The two-point comparison covers the negative-frequency null tests.
It therefore supplies annihilation on the compressed side. -/
theorem annihilates (a : Laws l o Ω C A) (b : Laws l r Ψ C' A')
    (two : ∀ g h, inner ℂ (o.j g) (o.j h) = inner ℂ (r.j g) (r.j h))
    (vac : ∀ f, A' f Ψ = 0) (f : F) : A f Ω = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [a.annihilate0, two, ← b.annihilate0, vac, inner_zero_right]

/-- Pointwise strong continuity of the flow suffices also for a
convergent sequence of inputs, by isometry. -/
theorem Orbit.moving (o : Orbit G H B) {x y : ℕ → H} {z : H}
    (hy : ∀ n, o.i (y n) = o.V n (x n)) (lim : Tendsto x atTop (𝓝 z)) :
    Tendsto y atTop (𝓝 z) := by
  rw [o.i.isometry.tendsto_nhds_iff, tendsto_iff_dist_tendsto_zero]
  have hz := tendsto_iff_dist_tendsto_zero.mp (o.strong z)
  have both := (tendsto_iff_dist_tendsto_zero.mp lim).add hz
  rw [zero_add] at both
  refine squeeze_zero (fun n ↦ dist_nonneg) (fun n ↦ ?_) both
  dsimp only [Function.comp_apply]
  rw [hy]
  exact (dist_triangle _ (o.V n z) _).trans_eq (by rw [(o.V n).isometry.dist_eq])

/-- The two free-field estimates involve only the transported vectors
in the vacuum and single-particle sectors. -/
structure Regular (l : Transport F G) (r : Orbit G K D) (Ψ : K) (c : ℕ → ℂ) : Prop where
  near : ∀ f, Tendsto (fun n ↦ r.shift Ψ (l.create n f)) atTop (𝓝 (r.j (l.pos f)))
  bound : ∀ f, ∃ M : ℝ, ∀ n, ‖c n • r.shift Ψ (l.annihilate n f)‖ ≤ M

variable {c : ℕ → ℂ}

/-- Transfer both estimates to the compressed representation using
only equality of two-point functions. -/
theorem transfer (a : Laws l o Ω C A) (b : Laws l r Ψ C' A')
    (two : ∀ g h, inner ℂ (o.j g) (o.j h) = inner ℂ (r.j g) (r.j h))
    (reg : Regular l r Ψ c) : Regular l o Ω c := by
  have gram (z w : G × ℂ) :
      inner ℂ (o.shift Ω z) (o.shift Ω w) = inner ℂ (r.shift Ψ z) (r.shift Ψ w) := by
    rw [a.shiftGram, b.shiftGram, two]
  constructor
  · intro f
    have same (z w : G × ℂ) :
        ‖o.shift Ω z - o.shift Ω w‖ = ‖r.shift Ψ z - r.shift Ψ w‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp only [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_sub_left,
        inner_sub_right, gram]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine (tendsto_iff_norm_sub_tendsto_zero.mp (reg.near f)).congr'
      (Eventually.of_forall fun n ↦ ?_)
    simpa [Orbit.shift] using (same (l.create n f) (l.pos f, 0)).symm
  · intro f
    obtain ⟨M,hM⟩ := reg.bound f
    refine ⟨M, fun n ↦ le_trans (le_of_eq ?_) (hM n)⟩
    rw [norm_smul, norm_smul]
    congr 1
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), gram]

theorem Laws.bounded (a : Laws l o Ω C A) (reg : Regular l o Ω c) (f : F) :
    ∃ M : ℝ, ∀ n, ‖c n • A f (o.state n)‖ ≤ M := by
  obtain ⟨M,hM⟩ := reg.bound f
  refine ⟨M, fun n ↦ ?_⟩
  rw [norm_smul, ← o.i.norm_map, a.annihilate, LinearIsometry.norm_map, ← norm_smul]
  exact hM n

theorem Laws.created (a : Laws l o Ω C A) (reg : Regular l o Ω c) (f : F) :
    Tendsto (fun n ↦ C f (o.state n)) atTop (𝓝 (C f Ω)) := by
  rw [a.create0]
  exact o.moving (fun n ↦ a.create n f) (reg.near f)

/-- The state derivatives agree on every single and ordered pair
probe. The only differentiability assumptions concern the two stress
orbits on their vacua. -/
theorem jets {p : CurrentTransfer.Field F H} {q : CurrentTransfer.Field F K}
    {t : H} {s : K} (a : Laws l o p.Ω p.C p.A) (b : Laws l r q.Ω q.C q.A)
    (two : ∀ g h, inner ℂ (o.j g) (o.j h) = inner ℂ (r.j g) (r.j h))
    (reg : Regular l r q.Ω c)
    (ht : Tendsto (fun n ↦ c n • (o.state n - p.Ω)) atTop (𝓝 t))
    (hs : Tendsto (fun n ↦ c n • (r.state n - q.Ω)) atTop (𝓝 s))
    (i : F ⊕ (F × F)) :
    inner ℂ t (p.probe i) = inner ℂ s (q.probe i) := by
  have reg' := transfer a b two reg
  rcases i with f | ⟨f,g⟩
  · exact CurrentTransfer.matchLimits (p := p) (q := q) f ht (a.bounded reg' f)
      (o.moving a.state tendsto_const_nhds) hs (b.bounded reg f)
      (r.moving b.state tendsto_const_nhds) (fun n ↦ (a.single f n).trans (b.single f n).symm)
  · exact CurrentTransfer.matchLimits (p := p) (q := q) f ht (a.bounded reg' f)
      (a.created reg' g) hs (b.bounded reg f) (b.created reg g)
      (fun n ↦ by rw [a.pair, b.pair, two])

end AreaAlgebra.CurrentFlow
