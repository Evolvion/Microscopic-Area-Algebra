import AreaAlgebra.CurrentLemma
import AreaAlgebra.CurrentWords

/-!
# Projection and cyclicity without a stress transformation law

Use the creation modes on the ambient domain D and their compression to
the domain H. One vector of the stress sector, in the sum of the free
single and pair sectors with nonzero single, is enough for the proof.
-/

open Filter Topology Set
namespace AreaAlgebra.CurrentDirect
open CurrentTests CurrentTransfer CurrentStress CurrentLemma CurrentSector

variable {F A S T H K B R D : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  {i : H →ₗᵢ[ℂ] K} {j : K →ₗᵢ[ℂ] B} {L : R →ₗᵢ[ℂ] B}
  {Y : Line →ₗ[ℝ] Module.End ℂ H} {Ω : H}

/-- Local current data after restriction. The concrete proof constructs
these from bounded net data, an invariant domain and the energy form. -/
structure Local (Y : Line →ₗ[ℝ] Module.End ℂ H) (Ω : H)
    (i : H →ₗᵢ[ℂ] K) (j : K →ₗᵢ[ℂ] B) (S T : Type*) where
  cuts : CurrentVacuum.Cuts Y i j S T
  cyclic : CurrentVacuum.Cyclic cuts Ω
  motion : CurrentVacuum.Motion Y Ω
  graph : CurrentEnergy.Graph Y Ω
  unit : ‖Ω‖ = 1
  fixed : ∀ v, (∀ t, motion.T t v = v) → ∃ z : ℂ, v = z • Ω
  J : SchwartzMap ℝ ℝ →ₗ[ℝ] Module.End ℂ H
  compact : ∀ u, J (CurrentModes.embed u) = Y u
  fourier : CurrentModes.FourierBound J

theorem Local.scalar (e : Local Y Ω i j S T) (f g : Line) :
    CurrentCCR.Scalar (Y f) (Y g) :=
  CurrentVacuum.scalar e.cuts e.motion e.graph e.unit e.fixed e.cyclic f g

variable {e : Local Y Ω i j S T}

/-- The two domains are identified inside the ambient Hilbert space.
Only creation is required. The annihilator on the compressed vacuum
is derived by adjunction. -/
structure Free (e : Local Y Ω i j S T) (L : R →ₗᵢ[ℂ] B) (F D : Type*)
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] where
  q : Field F D
  k : H →ₗᵢ[ℂ] D
  r : D →ₗᵢ[ℂ] B
  test : F → SchwartzMap ℝ ℂ
  common : k Ω = q.Ω
  embed : ∀ x, r (k x) = j (i x)
  one : ∀ f, ∃ x, L x = r (q.C f q.Ω)
  create : ∀ f x, P j (r (q.C f (k x))) =
    j (i (CurrentModes.smear e.J (test f) x))

/-- The witness is a vector, with no derivatives in the hypothesis. -/
def Witness (q : Field F D) (r : D →ₗᵢ[ℂ] B) (j : K →ₗᵢ[ℂ] B) : Prop :=
  ∃ a b : D, Sectors q a b ∧ P j (r (a+b)) = r (a+b)

variable (z : Free e L F D)

noncomputable def Free.modes : CurrentCCR.Modes Y F :=
  CurrentModes.modes (CurrentModes.Extension.ofFourier e.compact e.fourier) e.cuts.sym z.test

omit [CompleteSpace R] in
theorem Free.matrix (f : F) (x y : H) :
    inner ℂ (z.q.C f (z.k x)) (z.k y) = inner ℂ (z.modes.C f x) y := by
  rw [← z.r.inner_map_map, z.embed, ← onSector j (i y), ← symmetric, z.create,
    j.inner_map_map, i.inner_map_map]
  rfl

omit [CompleteSpace R] in
theorem Free.vacuum (f : F) : z.modes.A f Ω = 0 := by
  apply ext_inner_left ℂ
  intro x
  rw [← z.modes.adj f, ← z.matrix, z.common, z.q.adj, z.q.vac, inner_zero_right,
    inner_zero_right]

/-- Normalize only after measuring the strictly positive level. -/
noncomputable def Free.normal (ρ : ℝ) : Field F H :=
  (CurrentModes.scaled z.modes ρ⁻¹).field (Ω := Ω)
    (by rw [inner_self_eq_norm_sq_to_K, e.unit]; norm_num)
    (fun f ↦ by
      change ρ⁻¹ • z.modes.A f Ω = 0
      rw [z.vacuum, smul_zero]) e.cuts.sym e.scalar

omit [CompleteSpace R] in
theorem Free.lift {ρ : ℝ} (pos : 0 < ρ) (f : F) :
    P j (z.r (z.q.C f z.q.Ω)) = ρ • z.r (z.k ((z.normal ρ).C f Ω)) := by
  rw [← z.common, z.create, z.embed, ← Complex.coe_smul, ← map_smul, ← map_smul]
  change j (i (z.modes.C f Ω)) = j (i ((ρ : ℂ) • (ρ⁻¹ • z.modes.C f Ω)))
  rw [← Complex.coe_smul, Complex.ofReal_inv, smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr pos.ne')]

omit [CompleteSpace R] in
theorem Free.compress {ρ : ℝ} (pos : 0 < ρ)
    (gram : ∀ x y, inner ℂ (P j (L x)) (P j (L y)) = ((ρ^2 : ℝ) : ℂ) * inner ℂ x y) :
    Compression (z.normal ρ) z.q z.k ρ := by
  refine ⟨z.common, ?_, ?_⟩
  · intro f x y
    change _ = (ρ : ℂ) * inner ℂ (ρ⁻¹ • z.modes.C f x) y
    rw [z.matrix, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.ofReal_inv,
      mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr pos.ne')]
  · intro f g
    obtain ⟨x,hx⟩ := z.one f
    obtain ⟨y,hy⟩ := z.one g
    have hh := gram x y
    rw [← L.inner_map_map x y, hx, hy, z.lift pos, z.lift pos, ← Complex.coe_smul,
      ← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      z.r.inner_map_map, z.k.inner_map_map, z.r.inner_map_map, Complex.ofReal_pow, sq,
      ← mul_assoc] at hh
    exact mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr pos.ne')
      (Complex.ofReal_ne_zero.mpr pos.ne')) hh

/-- The single part of the witness belongs to the closed one-particle space. -/
theorem Free.signal {a b : D} (s : Sectors z.q a b) : ∃ x, L x = z.r b := by
  let W := (LinearMap.range L.toLinearMap).comap z.r.toLinearMap
  have hc : IsClosed (W : Set D) :=
    L.isometry.isClosedEmbedding.isClosed_range.preimage z.r.continuous
  suffices b ∈ W from this
  refine closure_minimal ?_ hc s.single
  apply SetLike.coe_subset_coe.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨f,rfl⟩
  exact z.one f

omit [CompleteSpace R] in
theorem Free.fixedTests {ρ : ℝ} (pos : 0 < ρ) (v : D) (fix : P j (z.r v) = z.r v) :
    Tests (z.normal ρ) z.q z.k ρ v := by
  intro f x
  rw [← z.r.inner_map_map, ← fix, ← symmetric, z.create]
  change inner ℂ (j (i (z.modes.C f x))) (z.r v) =
    (ρ : ℂ) * inner ℂ (z.k (ρ⁻¹ • z.modes.C f x)) v
  rw [← z.embed, z.r.inner_map_map, ← Complex.coe_smul, map_smul, inner_smul_left,
    Complex.conj_ofReal, Complex.ofReal_inv, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr pos.ne')]

/-- Simultaneously identify all one-particle vectors and the compression
on the common domain. No stress-flow covariance is used. -/
theorem Free.level (u : Affine j L A) (w : Witness z.q z.r j) :
    (∀ x, P j (L x) = L x) ∧ Compression (z.normal 1) z.q z.k 1 := by
  obtain ⟨a,b,s,fix⟩ := w
  obtain ⟨x,hx⟩ := z.signal s
  have pair : inner ℂ (L x) (z.r (a+b)) ≠ 0 := by
    rw [hx, z.r.inner_map_map, inner_add_right, s.orthogonal, zero_add]
    exact fun h ↦ s.signal (inner_self_eq_zero.mp h)
  let d : CurrentLevel.Data A (P j) L :=
    ⟨u.action, u.irreducible, x, z.r (a+b), fix, pair⟩
  obtain ⟨η,lo,hi,gram,full⟩ := CurrentLevel.level d
  have pos := Real.sqrt_pos.mpr lo
  have le : Real.sqrt η ≤ 1 := Real.sqrt_le_one.mpr hi
  have c := z.compress pos (by rwa [Real.sq_sqrt lo.le])
  have eq := c.rigid pos le s (z.fixedTests pos _ fix)
  rw [eq] at c
  exact ⟨full (by rw [← Real.sq_sqrt lo.le, eq, one_pow]), c⟩

/-- Lemma 48 via the single fixed vector. -/
theorem projection (u : Affine j L A) (w : Witness z.q z.r j) :
    ∀ x, P j (L x) = L x :=
  (z.level u w).1

/-- The vacuum assertion for any smearing whose value lies in the
one-particle subspace, without a requirement of positive frequency. -/
theorem compression (u : Affine j L A) (w : Witness z.q z.r j)
    (v : B) (one : ∃ x, L x = v) : P j v = v := by
  obtain ⟨x,rfl⟩ := one
  exact projection z u w x

/-- Cyclicity in Corollary 49 from totality of free creation words.
No covariance or density hypothesis about stress words occurs here. -/
theorem cyclic (u : Affine j L A) (w : Witness z.q z.r j)
    (total : Dense (↑(Submodule.span ℂ (range fun v ↦ z.r (CurrentWords.word z.q v))) : Set B)) :
    P j = 1 := by
  apply CurrentWords.cyclic (z.level u w).2 z.r (P j) _ total
  intro x
  rw [z.embed, onSector]

end AreaAlgebra.CurrentDirect
