import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Tactic.Linarith

/-!
# From bounded Weyl operators to locality on a smooth domain

Here H is the ambient current Hilbert space, K the stress vacuum sector,
and E the common invariant domain in K with its inherited inner product.
The fields on E are linear maps, with no continuity assumption. The
half-line generation, duality and differentiability of the Weyl orbits
are inputs. The two sine parameters tend to zero independently.
-/

open Filter Topology

namespace AreaAlgebra.CurrentWeyl

variable {E K H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Restrict the input to the stress sector and project the output back.
The ambient operator need not preserve the sector. -/
noncomputable def compress (j : K →ₗᵢ[ℂ] H) (W : H →L[ℂ] H) : K →L[ℂ] K :=
  j.toContinuousLinearMap.adjoint ∘L W ∘L j.toContinuousLinearMap

/-- Stress generators on a half-line, in the two representations.
Including inverse words gives the second intertwiner after adjunction. -/
structure HalfLine (j : K →ₗᵢ[ℂ] H) (S : Type*) where
  alg : VonNeumannAlgebra K
  ambient : S → H →L[ℂ] H
  stress : S → K →L[ℂ] K
  lift : ∀ s, ambient s ∘L j.toContinuousLinearMap = j.toContinuousLinearMap ∘L stress s
  inverses : ∀ s, ∃ r, ambient r = star (ambient s) ∧ stress r = star (stress s)
  generate : Set.centralizer (Set.centralizer (Set.range stress)) = ↑alg

variable {S T : Type*} {j : K →ₗᵢ[ℂ] H}

/-- The stress generators also intertwine orthogonal projection. -/
theorem HalfLine.project (B : HalfLine j S) (s : S) (x : H) :
    B.stress s (j.toContinuousLinearMap.adjoint x) =
      j.toContinuousLinearMap.adjoint (B.ambient s x) := by
  obtain ⟨r, ha, hb⟩ := B.inverses s
  have h := B.lift r
  rw [ha, hb, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint] at h
  have he := congrArg ContinuousLinearMap.adjoint h
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint] at he
  exact DFunLike.congr_fun he.symm x

/-- Commutation with the ambient generators puts the compression in the
commutant of the entire restricted half-line algebra. -/
theorem HalfLine.mem (B : HalfLine j S) {W : H →L[ℂ] H}
    (loc : ∀ s, Commute (B.ambient s) W) :
    compress j W ∈ B.alg.commutant := by
  rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant, ← B.generate,
    Set.centralizer_centralizer_centralizer, Set.mem_centralizer_iff]
  rintro _ ⟨s,rfl⟩
  ext x
  change B.stress s (j.toContinuousLinearMap.adjoint (W (j x))) =
    j.toContinuousLinearMap.adjoint (W (j (B.stress s x)))
  rw [B.project]
  have hw : B.ambient s (W (j x)) = W (B.ambient s (j x)) :=
    DFunLike.congr_fun (loc s).eq (j x)
  have hj : B.ambient s (j x) = j (B.stress s x) :=
    DFunLike.congr_fun (B.lift s) x
  rw [hw, hj]

/-- Duality on K makes two compressions commute even though compression
need not preserve a product of operators. -/
theorem opposite (L : HalfLine j S) (R : HalfLine j T)
    (dual : R.alg.commutant = L.alg)
    {A B : H →L[ℂ] H} (left : ∀ r, Commute (R.ambient r) A)
    (right : ∀ s, Commute (L.ambient s) B) :
    Commute (compress j A) (compress j B) := by
  have h := R.mem left
  rw [dual] at h
  exact VonNeumannAlgebra.mem_commutant_iff.mp (L.mem right) _ h

/-- The central difference (W(t) - W(-t))/(2 i t). -/
noncomputable def sine (W : ℝ → H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  (-Complex.I) • ((2 : ℝ)⁻¹ • (t⁻¹ • (W t - W (-t))))

theorem sineSelf {W : ℝ → H →L[ℂ] H} (rev : ∀ t, star (W t) = W (-t)) (t : ℝ) :
    IsSelfAdjoint (sine W t) := by
  unfold IsSelfAdjoint sine
  rw [star_smul, star_smul, star_smul, star_sub, rev, rev, neg_neg, star_trivial (2 : ℝ)⁻¹,
    star_trivial t⁻¹, Complex.star_def, map_neg, Complex.conj_I, neg_neg, ← neg_sub (W t),
    smul_neg, smul_neg, smul_neg, neg_smul]

omit [CompleteSpace H] in
/-- A generator derivative on a single vector suffices for convergence
of its sine differences. No uniform bound on the differences is used. -/
theorem sineLimit {W : ℝ → H →L[ℂ] H} {x y : H}
    (h : HasDerivAt (fun t ↦ W t x) (Complex.I • y) (0 : ℝ)) :
    Tendsto (fun t ↦ sine W t x) (𝓝[≠] (0 : ℝ)) (𝓝 y) := by
  have hq : Tendsto (fun t : ℝ ↦ t⁻¹ • (W t x - W 0 x)) (𝓝[≠] 0) (𝓝 (Complex.I • y)) := by
    simpa only [zero_add] using h.tendsto_slope_zero
  have hn : Tendsto (fun t : ℝ ↦ -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [id_eq, neg_zero] using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := ({0} : Set ℝ)ᶜ) (tendsto_id (α := ℝ) (x := 𝓝 0)).neg)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  have hl := ((hq.add (hq.comp hn)).const_smul (2 : ℝ)⁻¹).const_smul (-Complex.I)
  rw [← two_smul ℝ, inv_smul_smul₀ two_ne_zero, smul_smul, neg_mul,
    Complex.I_mul_I, neg_neg, one_smul] at hl
  refine hl.congr' (Eventually.of_forall fun t ↦ ?_)
  simp only [Function.comp_apply, inv_neg, neg_smul (t⁻¹), ← sub_eq_add_neg, ← smul_sub,
    sub_sub_sub_cancel_right, sine, smul_apply, sub_apply]

/-- The derivative of the ambient Weyl orbit is i times an ambient
current vector. Its projection yields the field on the smooth domain. -/
structure Generator (i : E →ₗᵢ[ℂ] K) (j : K →ₗᵢ[ℂ] H)
    (W : ℝ → H →L[ℂ] H) (X : Module.End ℂ E) : Prop where
  inverse : ∀ t, star (W t) = W (-t)
  derivative : ∀ x : E, ∃ z : H,
    HasDerivAt (fun t ↦ W t (j (i x))) (Complex.I • z) (0 : ℝ) ∧
    j.toContinuousLinearMap.adjoint z = i (X x)

variable {i : E →ₗᵢ[ℂ] K} {X Y : Module.End ℂ E}
  {W V : ℝ → H →L[ℂ] H}

/-- Projection after taking the sine quotient is continuous in the
ambient vector, even though the limiting field may be unbounded. -/
theorem Generator.strong (g : Generator i j W X) (x : E) :
    Tendsto (fun t ↦ compress j (sine W t) (i x)) (𝓝[≠] (0 : ℝ)) (𝓝 (i (X x))) := by
  obtain ⟨z,hd,hz⟩ := g.derivative x
  rw [← hz]
  exact (j.toContinuousLinearMap.adjoint.continuous.tendsto z).comp (sineLimit hd)

/-- Symmetry passes to a pointwise limit on the domain. -/
theorem symmetric {α : Type*} {l : Filter α} [l.NeBot] {A : α → K →L[ℂ] K}
    (sa : ∀ a, IsSelfAdjoint (A a))
    (lim : ∀ x : E, Tendsto (fun a ↦ A a (i x)) l (𝓝 (i (X x)))) :
    X.IsSymmetric := by
  intro x y
  rw [← i.inner_map_map (X x) y, ← i.inner_map_map x (X y)]
  exact tendsto_nhds_unique_of_eventuallyEq
    ((lim x).inner (tendsto_const_nhds (x := i y)))
    ((tendsto_const_nhds (x := i x)).inner (lim y))
    (Eventually.of_forall fun a ↦ (sa a).isSymmetric (i x) (i y))

/-- Use a product filter for the two parameters. Each approximant acts
only on fixed vectors, so no limit of products is assumed. The common
domain is intrinsic to E and both limit fields preserve it. -/
theorem commuteLimit {α β : Type*} {l : Filter α} {m : Filter β} [l.NeBot] [m.NeBot]
    {A : α → K →L[ℂ] K} {B : β → K →L[ℂ] K}
    (sa : ∀ a, IsSelfAdjoint (A a)) (sb : ∀ b, IsSelfAdjoint (B b))
    (ha : ∀ x : E, Tendsto (fun a ↦ A a (i x)) l (𝓝 (i (X x))))
    (hb : ∀ x : E, Tendsto (fun b ↦ B b (i x)) m (𝓝 (i (Y x))))
    (h : ∀ a b, Commute (A a) (B b)) :
    Commute X Y := by
  ext y
  change X (Y y) = Y (X y)
  apply ext_inner_left ℂ
  intro x
  rw [← symmetric sa ha x (Y y), ← symmetric sb hb x (X y),
    ← i.inner_map_map (X x) (Y y), ← i.inner_map_map (Y x) (X y)]
  refine tendsto_nhds_unique_of_eventuallyEq
    (((ha x).comp (tendsto_fst (g := m))).inner ((hb y).comp tendsto_snd))
    (((hb x).comp tendsto_snd).inner ((ha y).comp tendsto_fst))
    (Eventually.of_forall ?_)
  rintro ⟨a,b⟩
  change inner ℂ (A a (i x)) (B b (i y)) = inner ℂ (B b (i x)) (A a (i y))
  have he : A a (B b (i y)) = B b (A a (i y)) := DFunLike.congr_fun (h a b).eq (i y)
  exact ((sa a).isSymmetric (i x) (B b (i y))).trans
    ((congrArg (inner ℂ (i x)) he).trans ((sb b).isSymmetric (i x) (A a (i y))).symm)

/-- Locality for two real tests separated by a cut. Both the uncompressed
Weyl operators and the stress generators act on H. Duality concerns K. -/
theorem locality (L : HalfLine j S) (R : HalfLine j T)
    (dual : R.alg.commutant = L.alg)
    (left : ∀ r t, Commute (R.ambient r) (W t))
    (right : ∀ s t, Commute (L.ambient s) (V t))
    (gx : Generator i j W X) (gy : Generator i j V Y) : Commute X Y := by
  refine commuteLimit (fun a ↦ (sineSelf gx.inverse a).adjoint_conj j.toContinuousLinearMap)
    (fun b ↦ (sineSelf gy.inverse b).adjoint_conj j.toContinuousLinearMap)
    gx.strong gy.strong ?_
  intro a b
  apply opposite L R dual (A := sine W a) (B := sine V b)
  · intro r
    exact ((((left r a).sub_right (left r (-a))).smul_right a⁻¹).smul_right
      (2 : ℝ)⁻¹).smul_right (-Complex.I)
  · intro s
    exact ((((right s b).sub_right (right s (-b))).smul_right b⁻¹).smul_right
      (2 : ℝ)⁻¹).smul_right (-Complex.I)

/-- Partitions and splitting into real and imaginary parts express
disjoint tests as finite combinations of separated pairs. Different
pairs may use different cuts or reverse the order of the half-lines. -/
theorem partition {α β : Type*} (p : Finset α) (q : Finset β)
    (a : α → ℂ) (b : β → ℂ) (A : α → Module.End ℂ E) (B : β → Module.End ℂ E)
    (sep : ∀ s ∈ p, ∀ t ∈ q, Commute (A s) (B t)) :
    Commute (∑ s ∈ p, a s • A s) (∑ t ∈ q, b t • B t) := by
  refine Commute.sum_left _ _ _ (fun s hs ↦ Commute.sum_right _ _ _ (fun t ht ↦ ?_))
  exact ((sep s hs t ht).smul_left (a s)).smul_right (b t)

section Supports

open Metric Set TopologicalSpace
open scoped Distributions

/-- Smooth compactly supported tests on the entire real line. -/
abbrev Test (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  𝓓((⊤ : Opens ℝ), F)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Cover a compact support by finitely many balls of radius r/2.
At each step retain the part cut out by a smooth bump of outer radius r.
The remainder vanishes on the inner ball. This inductive formulation
avoids a choice of decomposition as input to the locality theorem. -/
theorem smallCells (f : Test F) (P : Test F → Prop) {r : ℝ} (hr : 0 < r)
    (zero : P 0) (add : ∀ u v, P u → P v → P (u + v))
    (small : ∀ x ∈ tsupport f, ∀ u : Test F, tsupport u ⊆ closedBall x r → P u) :
    P f := by
  classical
  let U : tsupport f → Set ℝ := fun x ↦ ball x.val (r / 2)
  have hc : tsupport f ⊆ ⋃ x, U x :=
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩, mem_ball_self (half_pos hr)⟩
  obtain ⟨s,hs⟩ := f.hasCompactSupport.isCompact.elim_finite_subcover U
    (fun _ ↦ isOpen_ball) hc
  suffices h : ∀ t : Finset (tsupport f), ∀ u : Test F,
      tsupport u ⊆ ⋃ x ∈ t, U x → P u from h s f hs
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro u hu
    have hz : u = 0 := by
      apply TestFunction.ext
      intro x
      exact image_eq_zero_of_notMem_tsupport (fun h ↦ by simpa using hu h)
    rwa [hz]
  | @insert x t _ ih =>
    intro u hu
    rw [Finset.set_biUnion_insert] at hu
    let b : ContDiffBump x.val := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    let v : Test F := ⟨(b : ℝ → ℝ) • (u : ℝ → F), b.contDiff.smul u.contDiff,
      u.hasCompactSupport.smul_left, subset_univ _⟩
    have hv : tsupport v ⊆ closedBall x.val r :=
      (tsupport_smul_subset_left b u).trans b.tsupport_eq.subset
    have hw : tsupport (u - v) ⊆ tsupport u :=
      (tsupport_sub u v).trans (union_subset Subset.rfl (tsupport_smul_subset_right b u))
    have hrm : tsupport (u - v) ⊆ ⋃ y ∈ t, U y := by
      intro z hz
      refine (hu (hw hz)).resolve_left ?_
      intro hball
      apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hz
      filter_upwards [b.eventuallyEq_one_of_mem_ball hball] with w hw'
      change u w - b w • u w = 0
      rw [show b w = 1 from hw', one_smul, sub_self]
    simpa only [add_sub_cancel] using add v (u - v) (small x.val x.property v hv) (ih _ hrm)

/-- Disjoint compact supports have a positive distance. Partition both
tests at a quarter of that distance, so every pair of pieces admits a
half-line cut. This also covers interlacing components of the supports. -/
theorem disjointOfCuts (A : Test F →+ Module.End ℂ E)
    (cut : ∀ a : ℝ, ∀ u v : Test F, tsupport u ⊆ Iio a → tsupport v ⊆ Ioi a →
      Commute (A u) (A v))
    {f g : Test F} (disj : Disjoint (tsupport f) (tsupport g)) :
    Commute (A f) (A g) := by
  have hc := f.hasCompactSupport.isCompact.prod g.hasCompactSupport.isCompact
  obtain ⟨r, hr, hsep⟩ := hc.exists_forall_le' (f := fun z ↦ dist z.1 z.2)
    (continuous_fst.dist continuous_snd).continuousOn (a := 0)
    (fun z hz ↦ dist_pos.mpr fun h ↦ disjoint_left.mp disj (h ▸ hz.1) hz.2)
  have hp : 0 < r/4 := by linarith
  refine smallCells f (fun u ↦ Commute (A u) (A g)) hp
    (by rw [map_zero]; exact Commute.zero_left _) ?_ ?_
  · intro u v hu hv
    rw [map_add]
    exact hu.add_left hv
  intro x hx u hu
  refine smallCells g (fun v ↦ Commute (A u) (A v)) hp
    (by rw [map_zero]; exact Commute.zero_right _) ?_ ?_
  · intro v w hv hw
    rw [map_add]
    exact hv.add_right hw
  intro y hy v hv
  have gap := hsep (x,y) ⟨hx,hy⟩
  change r ≤ dist x y at gap
  rw [Real.dist_eq, le_abs] at gap
  have ordered {a b : ℝ} {w z : Test F} (ab : r ≤ b-a)
      (hw : tsupport w ⊆ closedBall a (r/4)) (hz : tsupport z ⊆ closedBall b (r/4)) :
      Commute (A w) (A z) := by
    apply cut ((a+b)/2)
    · intro p h
      have h' := hw h
      rw [mem_closedBall, Real.dist_eq, abs_le] at h'
      exact mem_Iio.mpr (by linarith)
    · intro p h
      have h' := hz h
      rw [mem_closedBall, Real.dist_eq, abs_le] at h'
      exact mem_Ioi.mpr (by linarith)
  rcases gap with h | h
  · exact (ordered h hv hu).symm
  · exact ordered (by linarith) hu hv

/-- Locality on all disjoint real tests from half-line generation,
duality, ambient Weyl locality and the derivatives on smooth vectors. -/
theorem disjointLocality (L : ℝ → HalfLine j S) (R : ℝ → HalfLine j T)
    (dual : ∀ a, (R a).alg.commutant = (L a).alg)
    (A : Test ℝ →+ Module.End ℂ E) (U : Test ℝ → ℝ → H →L[ℂ] H)
    (gen : ∀ f, Generator i j (U f) (A f))
    (left : ∀ a (f : Test ℝ), tsupport f ⊆ Iio a → ∀ r t, Commute ((R a).ambient r) (U f t))
    (right : ∀ a (f : Test ℝ), tsupport f ⊆ Ioi a → ∀ s t, Commute ((L a).ambient s) (U f t))
    {f g : Test ℝ} (disj : Disjoint (tsupport f) (tsupport g)) :
    Commute (A f) (A g) := by
  apply disjointOfCuts A _ disj
  intro a u v hu hv
  exact locality (L a) (R a) (dual a) (left a u hu) (right a v hv) (gen u) (gen v)

/-- Restrict a complex-linear field to real test functions. -/
noncomputable def realField (A : Test ℂ →ₗ[ℂ] Module.End ℂ E) : Test ℝ →+ Module.End ℂ E :=
  A.toAddMonoidHom.comp
    (TestFunction.postcompCLM Complex.ofRealCLM).toLinearMap.toAddMonoidHom

open TestFunction in
theorem realImag (A : Test ℂ →ₗ[ℂ] Module.End ℂ E) (u : Test ℂ) :
    A u = realField A (postcompCLM Complex.reCLM u) +
      Complex.I • realField A (postcompCLM Complex.imCLM u) := by
  let asComplex (v : Test ℝ) : Test ℂ := postcompCLM Complex.ofRealCLM v
  have hu : u = asComplex (postcompCLM Complex.reCLM u) +
      Complex.I • asComplex (postcompCLM Complex.imCLM u) := by
    apply TestFunction.ext
    intro x
    change u x = ((u x).re : ℂ) + Complex.I * ((u x).im : ℂ)
    rw [mul_comm, Complex.re_add_im]
  exact (congrArg A hu).trans (by rw [map_add, map_smul]; rfl)

/-- Conjugate a complex test pointwise. -/
noncomputable def conjugate (f : Test ℂ) : Test ℂ :=
  TestFunction.postcompCLM Complex.conjCLE.toContinuousLinearMap f

open TestFunction in
/-- The formal adjoint on smooth vectors corresponds to conjugation of
the test. This uses the real generators, with no domain closure claim. -/
theorem formalAdjoint (A : Test ℂ →ₗ[ℂ] Module.End ℂ E)
    (U : Test ℝ → ℝ → H →L[ℂ] H)
    (gen : ∀ f, Generator i j (U f) (realField A f))
    (f : Test ℂ) (x y : E) :
    inner ℂ (A f x) y = inner ℂ x (A (conjugate f) y) := by
  have sym (u : Test ℝ) : (realField A u).IsSymmetric :=
    symmetric (fun a ↦ (sineSelf (gen u).inverse a).adjoint_conj j.toContinuousLinearMap)
      (gen u).strong
  have hre : postcompCLM Complex.reCLM (conjugate f) = postcompCLM Complex.reCLM f :=
    TestFunction.ext fun z ↦ Complex.conj_re (f z)
  have him : postcompCLM Complex.imCLM (conjugate f) = -postcompCLM Complex.imCLM f :=
    TestFunction.ext fun z ↦ Complex.conj_im (f z)
  rw [realImag A f, realImag A (conjugate f), hre, him, map_neg]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, inner_neg_right, sym _ x y,
    Complex.conj_I, neg_mul, mul_neg]

/-- Real and imaginary parts have support in the original support.
Locality of the restriction therefore determines complex locality. -/
theorem complexLocality (A : Test ℂ →ₗ[ℂ] Module.End ℂ E)
    (real : ∀ u v : Test ℝ, Disjoint (tsupport u) (tsupport v) →
      Commute (realField A u) (realField A v))
    {f g : Test ℂ} (disj : Disjoint (tsupport f) (tsupport g)) :
    Commute (A f) (A g) := by
  let part (p : ℂ →L[ℝ] ℝ) (u : Test ℂ) : Test ℝ := TestFunction.postcompCLM p u
  have hc (p q : ℂ →L[ℝ] ℝ) :
      Commute (realField A (part p f)) (realField A (part q g)) :=
    real _ _ (disj.mono (tsupport_comp_subset (map_zero p) f)
      (tsupport_comp_subset (map_zero q) g))
  rw [realImag A f, realImag A g]
  exact ((hc _ _).add_right ((hc _ _).smul_right Complex.I)).add_left
    (((hc _ _).add_right ((hc _ _).smul_right Complex.I)).smul_left Complex.I)

end Supports

end AreaAlgebra.CurrentWeyl
