import AreaAlgebra.CurrentEnergy
import AreaAlgebra.CurrentCells
import AreaAlgebra.CurrentCellBounds
import AreaAlgebra.CurrentPolynomial
import AreaAlgebra.CurrentCCR

/-!
# Reduction from bounded locality to the scalar commutator

All tests in this file are actual compactly supported smooth functions
on the real line. The proof uses the concrete mesh and polynomial
estimates. It first proves translation invariance of the vacuum
commutator and then uses the vacuum line and exterior vectors.
-/

open Filter Topology Set
namespace AreaAlgebra.CurrentVacuum
open CurrentTests CurrentWeyl CurrentEnergy CurrentCCR

/-- Assemble the exact partition and the L² bounds on meeting cells. -/
theorem meshes : CurrentForm.Meshes X d apart q := by
  intro f g
  obtain ⟨M,B,hB,part⟩ := CurrentCells.partition f g
  obtain ⟨A,bound⟩ := CurrentCellBounds.sizes B hB
  refine ⟨M,A,fun n hn ↦ ?_⟩
  obtain ⟨I,J,u,v,s,hf,hg,sub,card,disj,meet⟩ := part n hn
  obtain ⟨r,hr,cell⟩ := bound n hn
  refine ⟨I,J,u,v,s,hf,hg,sub,card,disj,fun p hp ↦ ?_⟩
  obtain ⟨a,⟨hs,hu,hu'⟩,⟨ht,hv,hv'⟩⟩ := meet p hp
  exact ⟨a,r,hr,cell a _ hs hu hu',cell a _ ht hv hv'⟩

theorem polynomials : CurrentForm.PolynomialLimits q X d :=
  CurrentPolynomial.polynomialLimits smooth product_apply q_nonneg control

variable {H K B S T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
  {Y : Line →ₗ[ℝ] Module.End ℂ H} {Ω : H}

/-- The stress-sector inclusion and the two half-lines at each cut.
Locality in the ambient space only involves bounded operators. -/
structure Cuts (Y : Line →ₗ[ℝ] Module.End ℂ H)
    (i : H →ₗᵢ[ℂ] K) (j : K →ₗᵢ[ℂ] B) (S T : Type*) where
  L : ℝ → HalfLine j S
  R : ℝ → HalfLine j T
  dual : ∀ a, (R a).alg.commutant = (L a).alg
  W : Line → ℝ → B →L[ℂ] B
  gen : ∀ f, Generator i j (W f) (Y f)
  left : ∀ a (f : Line), tsupport f ⊆ Iio a → ∀ r t, Commute ((R a).ambient r) (W f t)
  right : ∀ a (f : Line), tsupport f ⊆ Ioi a → ∀ s t, Commute ((L a).ambient s) (W f t)

variable {i : H →ₗᵢ[ℂ] K} {j : K →ₗᵢ[ℂ] B}

theorem Cuts.sym (b : Cuts Y i j S T) (f : Line) : Adj (Y f) (Y f) :=
  symmetric (fun a ↦ (sineSelf (b.gen f).inverse a).adjoint_conj j.toContinuousLinearMap)
    (b.gen f).strong

theorem Cuts.locality (b : Cuts Y i j S T) (f g : Line) (disj : apart f g) :
    Commute (Y f) (Y g) :=
  disjointLocality b.L b.R b.dual Y.toAddMonoidHom b.W b.gen b.left b.right disj

/-- Affine covariance of individual current fields on smooth vectors.
Only a countable shrinking sequence is required for dilations. -/
structure Motion (Y : Line →ₗ[ℝ] Module.End ℂ H) (Ω : H) where
  T : ℝ → H →ₗᵢ[ℂ] H
  S : ℕ → H →ₗᵢ[ℂ] H
  atZero : ∀ x, T 0 x = x
  cont : ∀ x, Continuous fun t ↦ T t x
  base : ∀ t, T t Ω = Ω
  rest : ∀ n, S n Ω = Ω
  shift : ∀ t f x, T t (Y f x) = Y (translate t f) (T t x)
  shrink : ∀ n f x, S n (Y f x) = Y (raw n f) (S n x)

/-- A covariant commutator evaluated at the vacuum transforms as
a bilinear form with values in the same representation. -/
theorem covariance (V : H →ₗᵢ[ℂ] H) (U : Line → Line) (fixed : V Ω = Ω)
    (cov : ∀ f x, V (Y f x) = Y (U f) (V x)) (f g : Line) :
    bracket Y Ω (U f) (U g) = V (bracket Y Ω f g) := by
  change Y (U f) (Y (U g) Ω) - Y (U g) (Y (U f) Ω) =
    V (Y f (Y g Ω) - Y g (Y f Ω))
  rw [map_sub, cov, cov, cov, cov, fixed]

/-- No assumption on the form, order, support or regularity of an
unknown distribution appears in the hypotheses. -/
theorem invariant (cuts : Cuts Y i j S T) (flow : Motion Y Ω)
    (bounds : Graph Y Ω) (unit : ‖Ω‖ = 1) (t : ℝ) (f g : Line) :
    flow.T t (bracket Y Ω f g) = bracket Y Ω f g := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  have alt (u v : Line) : bracket Y Ω u v = -bracket Y Ω v u :=
    (neg_sub (Y v (Y u Ω)) (Y u (Y v Ω))).symm
  have disjoint (u v : Line) (h : apart u v) : bracket Y Ω u v = 0 :=
    sub_eq_zero.mpr (DFunLike.congr_fun (cuts.locality u v h).eq Ω)
  exact CurrentTests.invariant (by positivity : 0 ≤ 3*bounds.κ^2)
    (estimate bounds unit) meshes polynomials alt disjoint
    (fun x ↦ (flow.T x).toLinearMap.restrictScalars ℝ)
    (fun n ↦ (flow.S n).toLinearMap.restrictScalars ℝ)
    flow.atZero flow.cont (fun x ↦ (flow.T x).norm_map) (fun n ↦ (flow.S n).norm_map)
    (fun x ↦ covariance (flow.T x) (translate x) (flow.base x) (flow.shift x))
    (fun n ↦ covariance (flow.S n) (raw n) (flow.rest n) (flow.shrink n)) t f g

/-- An arbitrary bounded exterior operator may be moved across a
compressed sine difference. Take the limit with both test vectors
fixed. Neither exterior image is required to be a smooth vector. -/
theorem Cuts.weak (cuts : Cuts Y i j S T) {a : ℝ} (f : Line)
    (left : tsupport f ⊆ Iio a) {V : K →L[ℂ] K} (hv : V ∈ (cuts.R a).alg) (x y : H) :
    inner ℂ (i (Y f x)) (V (i y)) = inner ℂ (i x) (V (i (Y f y))) := by
  let L (t : ℝ) := compress j (sine (cuts.W f) t)
  have lim (v : H) : Tendsto (fun t ↦ L t (i v)) (𝓝[≠] (0 : ℝ)) (𝓝 (i (Y f v))) :=
    (cuts.gen f).strong v
  refine tendsto_nhds_unique_of_eventuallyEq
    ((lim x).inner (tendsto_const_nhds (x := V (i y))))
    ((tendsto_const_nhds (x := i x)).inner ((V.continuous.tendsto _).comp (lim y)))
    (Eventually.of_forall fun t ↦ ?_)
  have sa : IsSelfAdjoint (L t) :=
    (sineSelf (cuts.gen f).inverse t).adjoint_conj j.toContinuousLinearMap
  have hc : L t ∈ (cuts.R a).alg.commutant := by
    apply (cuts.R a).mem
    intro r
    have h := cuts.left a f left r
    exact ((((h t).sub_right (h (-t))).smul_right t⁻¹).smul_right
      (2 : ℝ)⁻¹).smul_right (-Complex.I)
  have hcomm : V (L t (i y)) = L t (V (i y)) :=
    DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hc V hv) (i y)
  exact (sa.isSymmetric _ _).trans (congrArg (inner ℂ (i x)) hcomm.symm)

/-- Vacuum cyclicity for the right half-line at each cut. -/
def Cyclic (cuts : Cuts Y i j S T) (Ω : H) : Prop :=
  ∀ a, Dense (↑(Submodule.span ℂ {z | ∃ V ∈ (cuts.R a).alg, V (i Ω) = z}) : Set K)

/-- Use two weak identities and cyclicity. This avoids applying an
unbounded field to an exterior translate of the vacuum. -/
theorem Cuts.extend (cuts : Cuts Y i j S T) (cyclic : Cyclic cuts Ω)
    (f g : Line) (vac : ∃ z : ℂ, bracket Y Ω f g = z • Ω) : Scalar (Y f) (Y g) := by
  obtain ⟨z,hz⟩ := vac
  change Y f (Y g Ω) - Y g (Y f Ω) = z • Ω at hz
  obtain ⟨r, hr⟩ := (f.hasCompactSupport.isCompact.union g.hasCompactSupport.isCompact).bddAbove
  have lf : tsupport f ⊆ Iio (r+1) :=
    fun _ h ↦ lt_of_le_of_lt (hr (Or.inl h)) (lt_add_one _)
  have lg : tsupport g ⊆ Iio (r+1) :=
    fun _ h ↦ lt_of_le_of_lt (hr (Or.inr h)) (lt_add_one _)
  refine ⟨-star z, fun v ↦ ?_⟩
  apply i.injective
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  refine CurrentCyclicity.orthogonalSpan ?_ (cyclic (r+1) _)
  rintro _ ⟨V,hV,rfl⟩
  have he : inner ℂ (i (Y f (Y g v) - Y g (Y f v))) (V (i Ω)) =
      - inner ℂ (i v) (V (i (Y f (Y g Ω) - Y g (Y f Ω)))) := by
    rw [map_sub, inner_sub_left, cuts.weak f lf hV, cuts.weak g lg hV,
      cuts.weak g lg hV, cuts.weak f lf hV, map_sub, map_sub, inner_sub_right, neg_sub]
  rw [inner_sub_left, he, hz, map_smul, map_smul, map_smul, inner_smul_right,
    inner_smul_left, starRingEnd_apply, star_neg, star_star, neg_mul, sub_self]

/-- Translation invariance, the vacuum line and half-line cyclicity
suffice for scalar commutators on the common domain. -/
theorem scalar (cuts : Cuts Y i j S T) (flow : Motion Y Ω)
    (bounds : Graph Y Ω) (unit : ‖Ω‖ = 1)
    (ground : ∀ v, (∀ t, flow.T t v = v) → ∃ z : ℂ, v = z • Ω)
    (cyclic : Cyclic cuts Ω) (f g : Line) : Scalar (Y f) (Y g) :=
  cuts.extend cyclic f g (ground (bracket Y Ω f g)
    (fun t ↦ invariant cuts flow bounds unit t f g))

end AreaAlgebra.CurrentVacuum
