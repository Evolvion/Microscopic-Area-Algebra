import AreaAlgebra.CurrentVacuum
import AreaAlgebra.CurrentStress
import AreaAlgebra.CurrentAffine
import AreaAlgebra.CurrentGround
import AreaAlgebra.CurrentModes

/-!
# Lemma 48, from the representation inputs to the projection identity

B is the ambient current Hilbert space, K the stress vacuum sector,
R the one-particle space, and H and D are the smooth domains used
in the stress and free calculations. The maps i and j embed H into K
and K into B. Only the ambient Hilbert spaces must be complete.

The argument starts with bounded Weyl locality and half-line duality,
the energy bounds and transformation laws of the current, momentum
realizations and the free stress split. It derives scalar commutators,
the contracted Gram matrices, the relative norm bound and finally the
projection identity. Realizing the inputs for the physical nets is a
separate mathematical task.
-/

open Set Filter Topology MeasureTheory
namespace AreaAlgebra.CurrentLemma
open CurrentTests CurrentVacuum

variable {F G A S T H K B R D : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  {i : H →ₗᵢ[ℂ] K} {j : K →ₗᵢ[ℂ] B} {L : R →ₗᵢ[ℂ] B}
  {Y : Line →ₗ[ℝ] Module.End ℂ H} {Ω : H}

/-- Use the very inclusion appearing in the compressed Weyl generators. -/
noncomputable def P (j : K →ₗᵢ[ℂ] B) : B →L[ℂ] B :=
  j.toContinuousLinearMap ∘L j.toContinuousLinearMap.adjoint

theorem onSector (j : K →ₗᵢ[ℂ] B) (v : K) : P j (j v) = j v :=
  congrArg j (DFunLike.congr_fun j.adjoint_comp_self v)

theorem idempotent (j : K →ₗᵢ[ℂ] B) (v : B) : P j (P j v) = P j v :=
  onSector j (j.toContinuousLinearMap.adjoint v)

theorem symmetric (j : K →ₗᵢ[ℂ] B) (v w : B) :
    inner ℂ (P j v) w = inner ℂ v (P j w) := by
  let J := j.toContinuousLinearMap
  exact (J.adjoint_inner_right (J.adjoint v) w).symm.trans (J.adjoint_inner_left (J.adjoint w) v)

/-- The affine group acts compatibly on all three spaces. The one-particle
action is specified pointwise in positive momentum. -/
structure Affine (j : K →ₗᵢ[ℂ] B) (L : R →ₗᵢ[ℂ] B) (A : Type*) where
  U : A → R ≃ₗᵢ[ℂ] R
  V : A → B ≃ₗᵢ[ℂ] B
  W : A → K ≃ₗᵢ[ℂ] K
  one : ∀ a x, L (U a x) = V a (L x)
  sector : ∀ a x, j (W a x) = V a (j x)
  ψ : R →ₗᵢ[ℂ] CurrentAffine.Wave
  positive : ∀ x, ∀ᵐ p : ℝ, p ≤ 0 → ψ x p = 0
  act : ∀ a : ℝ, 0 < a → ∀ τ : ℝ, ∃ s : A, ∀ x, ∀ᵐ p : ℝ, 0 < p →
    ψ (U s x) p = Complex.exp (↑(τ*p) * Complex.I) * (Real.sqrt a : ℂ) * ψ x (a*p)

omit [CompleteSpace R] in
theorem Affine.reduce (u : Affine j L A) (a : A) (y : B) :
    P j (u.V a y) = u.V a (P j y) := by
  have he : j.toContinuousLinearMap.adjoint (u.V a y) =
      u.W a (j.toContinuousLinearMap.adjoint y) := by
    apply ext_inner_left ℂ
    intro w
    obtain ⟨x,rfl⟩ := (u.W a).surjective w
    rw [j.toContinuousLinearMap.adjoint_inner_right, (u.W a).inner_map_map,
      j.toContinuousLinearMap.adjoint_inner_right]
    change inner ℂ (j (u.W a x)) (u.V a y) = inner ℂ (j x) y
    rw [u.sector, (u.V a).inner_map_map]
  exact (congrArg j he).trans (u.sector a _)

noncomputable def Affine.action (u : Affine j L A) : CurrentLevel.Action A (P j) L :=
  ⟨u.U, u.V, u.one, u.reduce, idempotent j, symmetric j⟩

omit [CompleteSpace K] [CompleteSpace B] in
theorem Affine.irreducible (u : Affine j L A) : CurrentLevel.Irreducible u.U :=
  CurrentAffine.irreducible (CurrentAffine.Data.ofAction u.ψ u.positive u.act)

/-- Analytic data on one common smooth domain. The adjoints and
commutators of the frequency modes are deliberately absent. -/
structure Domain (Y : Line →ₗ[ℝ] Module.End ℂ H) (Ω : H)
    (i : H →ₗᵢ[ℂ] K) (j : K →ₗᵢ[ℂ] B) (S T : Type*) where
  cuts : Cuts Y i j S T
  cyclic : Cyclic cuts Ω
  motion : Motion Y Ω
  spectrum : CurrentGround.Data motion.T Ω
  graph : CurrentEnergy.Graph Y Ω
  J : SchwartzMap ℝ ℝ →ₗ[ℝ] Module.End ℂ H
  compact : ∀ u, J (CurrentModes.embed u) = Y u
  fourier : CurrentModes.FourierBound J

theorem Domain.scalar (e : Domain Y Ω i j S T) (f g : Line) :
    CurrentCCR.Scalar (Y f) (Y g) :=
  CurrentVacuum.scalar e.cuts e.motion e.graph e.spectrum.unit
    (fun _ h ↦ CurrentGround.fixed e.spectrum h) e.cyclic f g

/-- The measured ratio is the normalization ρ, with ρ² = η. It is
taken on the nonzero single-particle term of the original stress. -/
noncomputable def ρ (z : CurrentStress.Comparison (P j) L (j.comp i) Ω F G D) : ℝ :=
  CurrentStress.ratio (P j) (z.r.i z.singleTerm)

/-- Use the very test labels transported by the reference flow. -/
noncomputable def Domain.modes (e : Domain Y Ω i j S T)
    (z : CurrentStress.Comparison (P j) L (j.comp i) Ω F G D) : CurrentCCR.Modes Y F :=
  CurrentModes.scaled
    (CurrentModes.modes (CurrentModes.Extension.ofFourier e.compact e.fourier)
      e.cuts.sym (fun f ↦ z.transport.test (z.l.pos f))) (ρ z)⁻¹

/-- Identify the raw field on the stress domain by orthogonal compression.
The affine identity here is for the uncompressed ambient current at the
original parameter λ. The anomaly is its logarithmic-derivative integral.
No transformed compressed-field identity is assumed. -/
structure Realization (e : Domain Y Ω i j S T)
    (z : CurrentStress.Comparison (P j) L (j.comp i) Ω F G D) where
  U : ℕ → B ≃ₗᵢ[ℂ] B
  J : G → B → B
  conjugate : ∀ f, z.transport.test (z.l.neg f) =
    CurrentModes.conjugate (z.transport.test (z.l.pos f))
  common : j (i Ω) = z.r.i z.q.Ω
  reduce : ∀ n v, P j (U n v) = U n (P j v)
  strong : ∀ v, Tendsto (fun n ↦ U n v) atTop (𝓝 v)
  state : ∀ n, j (i (z.state n)) = U n (j (i Ω))
  initial : ∀ g, J g (j (i Ω)) = z.r.i (z.r.j g)
  compress : ∀ g x, P j (J g (j (i x))) =
    j (i (CurrentModes.smear e.J (z.transport.test g) x))
  affine : ∀ n g k,
    (∀ x, z.transport.test k x =
      z.transport.test g (z.transport.path.toFlow.V n x)) →
    J g (U n (j (i Ω))) = U n (z.r.i (z.r.j k) +
      z.transport.path.toFlow.anomaly z.coupling (z.transport.test g) n • j (i Ω))

variable {e : Domain Y Ω i j S T} {z : CurrentStress.Comparison (P j) L (j.comp i) Ω F G D}

/-- Construct the normalized current vectors and orbit in the same
ambient space in which the half-line argument was carried out. -/
noncomputable def Realization.orbit (w : Realization e z) : CurrentFlow.Orbit G H B where
  i := j.comp i
  V n := (w.U n).toLinearIsometry.comp (j.comp i)
  state := z.state
  j g := (ρ z)⁻¹ • CurrentModes.smear e.J (z.transport.test g) Ω
  strong x := w.strong (j (i x))

omit [CompleteSpace R] in
theorem Realization.shift (w : Realization e z) (pos : 0 < ρ z)
    (g : G) (v : ℕ → G × ℂ)
    (carried : CurrentRegular.Carried z.transport.path.toFlow
      z.transport.test z.transport.γ g v) (n : ℕ) :
    w.J g (w.U n (j (i Ω))) = w.U n (z.r.i (z.r.j (v n).1) +
      ((ρ z : ℂ) * (v n).2) • j (i Ω)) := by
  obtain ⟨test,scalar⟩ := carried n
  have coeff : z.transport.γ = (z.coupling : ℂ) / (ρ z : ℂ) := z.coefficient
  rw [w.affine n g _ test, scalar, coeff]
  unfold CurrentRegular.Flow.anomaly
  rw [← mul_assoc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr pos.ne')]

omit [CompleteSpace R] in
/-- Write a projected field as ρ times the corresponding normalized mode. -/
theorem Realization.rescale (w : Realization e z) (pos : 0 < ρ z) (g : G) (x : H) :
    P j (w.J g (j (i x))) = ρ z • (j.comp i) ((ρ z)⁻¹ •
      CurrentModes.smear e.J (z.transport.test g) x) := by
  rw [w.compress, ← Complex.coe_smul, ← Complex.coe_smul,
    map_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ pos.ne', Complex.ofReal_one,
    one_smul]
  rfl

/-- Supply the two signs of frequency and the shift to the projected
flow proof. Cancellation is carried out only after proving ρ positive. -/
noncomputable def Realization.project (w : Realization e z) (pos : 0 < ρ z) :
    CurrentProjected.Data (P j) (ρ z) z.l w.orbit z.r Ω z.q.Ω (e.modes z).C (e.modes z).A where
  U n := (w.U n).toLinearIsometry
  J := w.J
  common := w.common
  vacuum := onSector j _
  reduce := w.reduce
  restrict _ _ := rfl
  state := w.state
  initial := w.initial
  normalized g := by
    rw [← w.initial]
    exact w.rescale pos g Ω
  positive f x := w.rescale pos (z.l.pos f) x
  negative f x := by
    have he := w.rescale pos (z.l.neg f) x
    rw [w.conjugate] at he
    exact he
  create n f := w.shift pos _ _ (z.transport.create f) n
  annihilate n f := w.shift pos _ _ (z.transport.annihilate f) n

/-- Lemma 48 on the entire one-particle space. There is no input
of irreducibility, compressed scalar commutators, matching stress
pairings, compressed stress components or a value of the retained norm. -/
theorem projection (u : Affine j L A) (e : Domain Y Ω i j S T)
    (z : CurrentStress.Comparison (P j) L (j.comp i) Ω F G D) (w : Realization e z) :
    ∀ x, P j (L x) = L x :=
  CurrentStress.noLoss (o := w.orbit) u.action u.irreducible
    (e.modes z) z (onSector j (i z.t)) rfl w.project e.cuts.sym e.scalar

/-- Each smeared free vacuum current is unchanged by the projection
onto the stress sector, as stated in the paper. -/
theorem compression (u : Affine j L A) (e : Domain Y Ω i j S T)
    (z : CurrentStress.Comparison (P j) L (j.comp i) Ω F G D) (w : Realization e z)
    (g : G) : P j (w.J g (j (i Ω))) = w.J g (j (i Ω)) := by
  obtain ⟨x,hx⟩ := z.test g
  rw [w.initial, ← hx]
  exact projection u e z w x

/-- Interface to Corollary 49. These are the remaining orbit, domain
and density assumptions in the ambient space. The single-current
input of CurrentCyclicity.cyclic is supplied by Lemma 48 itself. -/
theorem stressCyclic (u : Affine j L A) (e : Domain Y Ω i j S T)
    (z : CurrentStress.Comparison (P j) L (j.comp i) Ω F G D) (w : Realization e z)
    {I : Type*} (U : I → B →L[ℂ] B) (E : Submodule ℂ B) (realTest : Line → G)
    (stableP : ∀ x ∈ E, P j x ∈ E)
    (stable : ∀ f x, x ∈ E → w.J (realTest f) x ∈ E)
    (sym : ∀ f x, x ∈ E → ∀ y ∈ E, inner ℂ (w.J (realTest f) x) y = inner ℂ x (w.J (realTest f) y))
    (vacE : j (i Ω) ∈ E) (dom : ∀ s, U s (j (i Ω)) ∈ E)
    (total : ∀ x, P j x ∈ closure (↑(Submodule.span ℂ
      (range fun s ↦ U s (j (i Ω)))) : Set B))
    (reduce : ∀ s x, P j (U s x) = U s (P j x))
    (cov : ∀ s f, ∃ g a, w.J (realTest f) (U s (j (i Ω))) =
      U s (w.J (realTest g) (j (i Ω)) + (a : ℂ) • j (i Ω)))
    (fock : Dense (↑(Submodule.span ℂ
      (range (CurrentCyclicity.word (fun f ↦ w.J (realTest f)) (j (i Ω))))) : Set B)) :
    P j = 1 :=
  CurrentCyclicity.cyclic (J := fun f ↦ w.J (realTest f)) (idempotent j) (symmetric j) stableP stable sym vacE dom
    total (onSector j _) (fun f ↦ compression u e z w (realTest f)) reduce cov fock

end AreaAlgebra.CurrentLemma
