import AreaAlgebra.CurrentCCR
import AreaAlgebra.CurrentProjected
import AreaAlgebra.CurrentRegular
import AreaAlgebra.CurrentLevel

/-!
# Norm saturation from one free stress decomposition

Write the original stress derivative in the ambient Fock space as
a + b, a pair and a nonzero single. The comparison stress is a + b/ρ,
where ρ is the ratio of projected to original single-particle norms,
measured on b. The same pair occurs on both sides. Neither its norm
nor a formula for the total stress norm is needed.
-/

open Filter Topology Set
namespace AreaAlgebra.CurrentStress
open CurrentTransfer CurrentFlow CurrentCCR

variable {F G H K B R S : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R]

/-- These are free-field sector statements. No compressed stress
components or compressed-stress pairings appear. -/
structure Sectors (q : Field F K) (a b : K) : Prop where
  pair : a ∈ closure (↑(Submodule.span ℂ
    (range fun z : F × F ↦ q.C z.1 (q.C z.2 q.Ω))) : Set K)
  single : b ∈ closure (↑(Submodule.span ℂ (range fun f ↦ q.C f q.Ω)) : Set K)
  signal : b ≠ 0

variable {q : Field F K} {a b : K}

theorem Sectors.orthogonal (s : Sectors q a b) : inner ℂ b a = 0 := by
  apply CurrentCyclicity.orthogonalSpan _ s.pair
  rintro _ ⟨⟨f,g⟩,rfl⟩
  rw [← inner_conj_symm]
  suffices inner ℂ (q.C f (q.C g q.Ω)) b = 0 by rw [this, map_zero]
  apply CurrentCyclicity.orthogonalSpan _ s.single
  rintro _ ⟨k,rfl⟩
  rw [← inner_conj_symm, CurrentPairs.orthogonal q.vac q.adj q.ccr, map_zero]

theorem Sectors.total (s : Sectors q a b) (u : ℝ) :
    a + u • b ∈ closure (↑(Submodule.span ℂ (range q.probe)) : Set K) := by
  let W := (Submodule.span ℂ (range q.probe)).topologicalClosure
  have ha : a ∈ W := by
    refine closure_mono (Submodule.span_mono ?_ : _ ≤ Submodule.span ℂ (range q.probe)) s.pair
    rintro _ ⟨⟨f,g⟩,rfl⟩
    exact ⟨.inr (f,g),rfl⟩
  have hb : b ∈ W := by
    refine closure_mono (Submodule.span_mono ?_ : _ ≤ Submodule.span ℂ (range q.probe)) s.single
    rintro _ ⟨f,rfl⟩
    exact ⟨.inl f,rfl⟩
  rw [← Complex.coe_smul]
  exact W.add_mem ha (W.smul_mem _ hb)

/-- Orthogonality eliminates the common pair. A strictly smaller
retained norm would strictly increase the comparison stress norm. -/
theorem Sectors.rigid (s : Sectors q a b) {ρ : ℝ} (pos : 0 < ρ) (upper : ρ ≤ 1)
    (bound : ‖a + ρ⁻¹ • b‖ ≤ ‖a + b‖) : ρ = 1 := by
  have h := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr bound
  have hab : inner ℂ a b = 0 := by rw [← inner_conj_symm, s.orthogonal, map_zero]
  have haz : inner ℂ a (ρ⁻¹ • b) = 0 := by
    rw [← Complex.coe_smul, inner_smul_right, hab, mul_zero]
  rw [norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), haz, hab, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr pos)] at h
  have le : ρ⁻¹ * ‖b‖ ≤ ‖b‖ := by
    apply (sq_le_sq₀ (mul_nonneg (inv_nonneg.mpr pos.le) (norm_nonneg _)) (norm_nonneg _)).mp
    linarith
  have hi : ρ⁻¹ ≤ 1 := (mul_le_mul_iff_left₀ (norm_pos_iff.mpr s.signal)).mp
    (le.trans (one_mul ‖b‖).symm.le)
  exact le_antisymm upper ((inv_le_one₀ pos).mp hi)

/-- The norm ratio is defined by one measurement on the nonzero
linear stress term. No value for the compression level is presupposed. -/
noncomputable def ratio (P : B →L[ℂ] B) (v : B) : ℝ := ‖P v‖ / ‖v‖

variable {o : Orbit G H B} {r : Orbit G K B} {P : B →L[ℂ] B} {L : R →ₗᵢ[ℂ] B}
  {t Ω : H}

variable [CompleteSpace B] [CompleteSpace R]

/-- The nonzero single component supplies the witness for the spectral
argument. Evaluate the common Gram factor on that same component. -/
theorem measured (action : CurrentLevel.Action S P L)
    (irr : CurrentLevel.Irreducible action.U) (sec : Sectors q a b)
    (fixed : P (o.i t) = o.i t) (split : o.i t = r.i (a+b))
    (one : ∃ x, L x = r.i b) :
    let ρ := ratio P (r.i b)
    0 < ρ ∧ ρ ≤ 1 ∧
    (∀ x y, inner ℂ (P (L x)) (P (L y)) = ((ρ^2 : ℝ) : ℂ) * inner ℂ x y) ∧
    (ρ = 1 → ∀ x, P (L x) = L x) := by
  obtain ⟨x,hx⟩ := one
  have pair : inner ℂ (L x) (o.i t) ≠ 0 := by
    rw [hx, split, r.i.inner_map_map, inner_add_right, sec.orthogonal, zero_add]
    exact fun h ↦ sec.signal (inner_self_eq_zero.mp h)
  let d : CurrentLevel.Data S P L := ⟨action, irr, x, o.i t, fixed, pair⟩
  obtain ⟨η,hη,hmax,hpair,hfix⟩ := CurrentLevel.level d
  let ρ := ratio P (r.i b)
  have nonneg : 0 ≤ ρ := div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hb : ‖b‖ ≠ 0 := (norm_pos_iff.mpr sec.signal).ne'
  have square : ρ^2 = η := by
    have hh := hpair x x
    have he : ‖P (r.i b)‖^2 = η * ‖r.i b‖^2 := by
      have hh' : ‖P (L x)‖^2 = η * ‖x‖^2 := by
        apply Complex.ofReal_injective
        simpa [inner_self_eq_norm_sq_to_K, pow_two] using hh
      rw [← hx, L.norm_map, hh']
    change (‖P (r.i b)‖ / ‖r.i b‖)^2 = η
    rw [div_pow, he, r.i.norm_map, mul_div_cancel_right₀ _ (pow_ne_zero 2 hb)]
  change 0 < ρ ∧ ρ ≤ 1 ∧ _
  refine ⟨lt_of_le_of_ne nonneg (fun hz ↦ hη.ne (by rw [← square, ← hz]; norm_num)),
    ?_, ?_, fun h ↦ hfix (by rw [← square, show ρ = 1 from h, one_pow])⟩
  · nlinarith
  · change ∀ x y, inner ℂ (P (L x)) (P (L y)) = ((ρ^2 : ℝ) : ℂ) * inner ℂ x y
    rw [square]
    exact hpair

omit [CompleteSpace B] [CompleteSpace R] in
/-- Identify the two-point function of the normalized compression
with the free one for all transported tests. -/
theorem twoPoint {ρ : ℝ} (pos : 0 < ρ)
    (pair : ∀ x y, inner ℂ (P (L x)) (P (L y)) = ((ρ^2 : ℝ) : ℂ) * inner ℂ x y)
    (one : ∀ g, ∃ x, L x = r.i (r.j g))
    (normalized : ∀ g, P (r.i (r.j g)) = ρ • o.i (o.j g)) (g h : G) :
    inner ℂ (o.j g) (o.j h) = inner ℂ (r.j g) (r.j h) := by
  obtain ⟨x,hx⟩ := one g
  obtain ⟨y,hy⟩ := one h
  have eq := pair x y
  rw [← L.inner_map_map x y, hx, hy, normalized, normalized, ← Complex.coe_smul,
    ← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    o.i.inner_map_map, r.i.inner_map_map, Complex.ofReal_pow, sq, ← mul_assoc] at eq
  exact mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr pos.ne')
    (Complex.ofReal_ne_zero.mpr pos.ne')) eq

omit [CompleteSpace B] in
/-- The ambient single-particle subspace is closed. The free linear
term belongs to it by approximation with creation probes. -/
theorem oneParticle {l : Transport F G} (sec : Sectors q a b)
    (free : Laws l r q.Ω q.C q.A) (one : ∀ g, ∃ x, L x = r.i (r.j g)) :
    ∃ x, L x = r.i b := by
  let W := (LinearMap.range L.toLinearMap).comap r.i.toLinearMap
  have hc : IsClosed (W : Set K) :=
    L.isometry.isClosedEmbedding.isClosed_range.preimage r.i.continuous
  suffices b ∈ W from this
  refine closure_minimal ?_ hc sec.single
  apply SetLike.coe_subset_coe.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨f,rfl⟩
  change q.C f q.Ω ∈ W
  rw [free.create0]
  exact one _

/-- Inputs from the original stress and the free reference flow. The
scale used in both the field and the reference tangent is determined
from the original projection itself. The free CCR are required only
in the reference representation. -/
structure Comparison (P : B →L[ℂ] B) (L : R →ₗᵢ[ℂ] B)
    (ι : H →ₗᵢ[ℂ] B) (Ω : H) (F G K : Type*)
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  q : Field F K
  state : ℕ → H
  r : Orbit G K B
  l : Transport F G
  c : ℕ → ℂ
  t : H
  a : K
  linear : K
  coupling : ℝ
  positive : 0 < coupling
  sectors : Sectors q a linear
  test : ∀ g, ∃ x, L x = r.i (r.j g)
  split : ι t = r.i (a + coupling • linear)
  freeFlow : Laws l r q.Ω q.C q.A
  transport : CurrentRegular.Data l r c
  coefficient : transport.γ =
    (coupling : ℂ) / (ratio P (r.i (coupling • linear)) : ℂ)
  original : Tendsto (fun n ↦ c n • (state n - Ω)) atTop (𝓝 t)
  reference : Tendsto (fun n ↦ c n • (r.state n - q.Ω)) atTop
    (𝓝 (a + transport.γ • linear))

variable {ι : H →ₗᵢ[ℂ] B}

/-- The original one-particle term is the unscaled derivative times
the nonzero coupling. -/
noncomputable def Comparison.singleTerm (z : Comparison P L ι Ω F G K) : K :=
  z.coupling • z.linear

omit [CompleteSpace B] [CompleteSpace R] in
theorem Comparison.scaled (z : Comparison P L ι Ω F G K) : Sectors z.q z.a z.singleTerm := by
  refine ⟨z.sectors.pair, ?_, smul_ne_zero z.positive.ne' z.sectors.signal⟩
  let W := (Submodule.span ℂ (range fun f ↦ z.q.C f z.q.Ω)).topologicalClosure
  change z.coupling • z.linear ∈ W
  rw [← Complex.coe_smul]
  exact W.smul_mem _ z.sectors.single

omit [CompleteSpace B] [CompleteSpace R] in
theorem Comparison.tangent (z : Comparison P L ι Ω F G K) :
    Tendsto (fun n ↦ z.c n • (z.r.state n - z.q.Ω)) atTop
      (𝓝 (z.a + (ratio P (z.r.i z.singleTerm))⁻¹ • z.singleTerm)) := by
  have h := z.reference
  rw [z.coefficient, div_eq_mul_inv, mul_comm (z.coupling : ℂ), ← Complex.ofReal_inv,
    mul_smul, Complex.coe_smul, Complex.coe_smul] at h
  exact h

/-- The stress comparison concludes the one-particle assertion on
every vector in the one-particle space. The compressed CCR are
constructed from scalar real commutators and frequency limits. -/
theorem noLoss {E : Type*} {Y : E → Module.End ℂ H}
    (action : CurrentLevel.Action S P L) (irr : CurrentLevel.Irreducible action.U)
    (m : Modes Y F) (z : Comparison P L o.i Ω F G K)
    (fixed : P (o.i z.t) = o.i z.t) (state : o.state = z.state)
    (project : 0 < ratio P (z.r.i z.singleTerm) →
      CurrentProjected.Data P (ratio P (z.r.i z.singleTerm)) z.l o z.r Ω z.q.Ω m.C m.A)
    (sym : ∀ f, Adj (Y f) (Y f)) (scalar : ∀ f g, Scalar (Y f) (Y g)) :
    ∀ x, P (L x) = L x := by
  have sec := z.scaled
  have one := oneParticle sec z.freeFlow z.test
  obtain ⟨pos,upper,pair,full⟩ := measured action irr sec fixed z.split one
  have ambient := project pos
  have realFlow := ambient.laws action.symP z.freeFlow pos
  have two := twoPoint pos pair z.test ambient.normalized
  have vac := annihilates realFlow z.freeFlow two z.q.vac
  let p := m.field realFlow.unit vac sym scalar
  have same (f g : F) : inner ℂ (p.C f p.Ω) (p.C g p.Ω) =
      inner ℂ (z.q.C f z.q.Ω) (z.q.C g z.q.Ω) := by
    change inner ℂ (m.C f Ω) (m.C g Ω) = _
    rw [realFlow.create0, realFlow.create0, two, z.freeFlow.create0, z.freeFlow.create0]
  have deriv : Tendsto (fun n ↦ z.c n • (o.state n - Ω)) atTop (𝓝 z.t) := by
    rw [state]
    exact z.original
  have tested := jets (p := p) (q := z.q) realFlow z.freeFlow two
    (CurrentRegular.regular z.freeFlow z.transport) deriv z.tangent
  have le := normTransfer (probeGram same) (sec.total _) tested
  apply full
  apply sec.rigid pos upper
  exact le.trans_eq (by rw [← o.i.norm_map, z.split, z.r.i.norm_map, Comparison.singleTerm])

end AreaAlgebra.CurrentStress
