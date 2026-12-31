import AreaAlgebra.CurrentGraph
import AreaAlgebra.CurrentZero

/-!
# Bounded net data and the constructed current

Covariance is imposed on the bounded Weyl operators. Differentiating
at the identity gives covariance of the uncompressed current. Projection
to the sector and covariance there are deductions, with the same
inclusion used throughout.
-/

open Filter Topology Set
open scoped SchwartzMap Classical
namespace AreaAlgebra.CurrentNet
open CurrentFock CurrentMomentum CurrentTests CurrentRestriction CurrentWeyl
open CurrentQuadrature CurrentOperator CurrentVacuum CurrentModel
noncomputable section

def shift (t : ℝ) : Change := ⟨1,one_pos,t⟩
def dilation (n : ℕ) : Change := ⟨scale n,scale_pos n,0⟩

variable {ι K S T : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {b : Basis ι} {E : Submodule ℂ (Space ι)} {j : K →ₗᵢ[ℂ] Space ι} {Ω : E}
  {h : Invariant b.b E}

/-- The domain, ambient affine unitaries and real Weyl operators. -/
structure Action (b : Basis ι) (h : Invariant b.b E) (j : K →ₗᵢ[ℂ] Space ι) (Ω : E) where
  group : Symmetry b.b j
  smooth : ∀ s (x : E), group.V s x.1 ∈ E
  vacuum : Ω.1 = embed ι (state 0)
  invariant : ∀ s, group.V s Ω.1 = Ω.1
  identity : ∀ x, group.V (shift 0) x = x
  continuous : ∀ x, Continuous (fun t ↦ group.V (shift t) x)
  W : Line → ℝ → Space ι →L[ℂ] Space ι
  inverse : ∀ f t, star (W f t) = W f (-t)
  derivative : ∀ f (x : E), HasDerivAt (fun t ↦ W f t x.1)
    (Complex.I • (compact h.J f x).1) (0 : ℝ)
  translation : ∀ t f r x, group.V (shift t) (W f r x) =
    W (translate t f) r (group.V (shift t) x)
  scaling : ∀ n f r x, group.V (dilation n) (W f r x) =
    W (raw n f) r (group.V (dilation n) x)

variable (a : Action b h j Ω)

def Action.act (s : Change) : E →ₗᵢ[ℂ] E where
  toLinearMap := ((a.group.V s).toLinearMap.comp E.subtype).codRestrict E (a.smooth s)
  norm_map' x := (a.group.V s).norm_map x.1

omit [CompleteSpace K] in
theorem Action.fixed (s : Change) : a.act s Ω = Ω := Subtype.ext (a.invariant s)

theorem Action.reduces (p : Stable j E) (s : Change) (x : E) :
    p.cut (a.act s x) = a.act s (p.cut x) :=
  Subtype.ext (a.group.affine.reduce s x.1)

omit [CompleteSpace K] in
theorem Action.covariant (s : Change) (f g : Line)
    (cov : ∀ r x, a.group.V s (a.W f r x) = a.W g r (a.group.V s x)) (x : E) :
    a.act s (compact h.J f x) = compact h.J g (a.act s x) := by
  let V := (a.group.V s).toContinuousLinearEquiv.toContinuousLinearMap
  have hd := (V.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (a.derivative f x)
  have he : (V.restrictScalars ℝ) ∘ (fun t ↦ a.W f t x.1) =
      fun t ↦ a.W g t (a.act s x).1 := funext (fun t ↦ cov t x.1)
  rw [he] at hd
  have eq := hd.unique (a.derivative g (a.act s x))
  change V (Complex.I • (compact h.J f x).1) = _ at eq
  rw [map_smul] at eq
  exact Subtype.ext (smul_right_injective _ Complex.I_ne_zero eq)

def Action.motion : Motion (compact h.J) Ω where
  T t := a.act (shift t)
  S n := a.act (dilation n)
  atZero x := Subtype.ext (a.identity x.1)
  cont x := (a.continuous x.1).subtype_mk (fun t ↦ a.smooth (shift t) x)
  base t := a.fixed (shift t)
  rest n := a.fixed (dilation n)
  shift t f := a.covariant _ _ _ (a.translation t f)
  shrink n f := a.covariant _ _ _ (a.scaling n f)

/-- Only the restricted stress net needs half-line duality here.
The exterior commutations are statements about bounded operators. -/
structure Lines (a : Action b h j Ω) (S T : Type*) where
  L : ℝ → HalfLine j S
  R : ℝ → HalfLine j T
  dual : ∀ c, (R c).alg.commutant = (L c).alg
  left : ∀ c (f : Line), tsupport f ⊆ Iio c → ∀ r t, Commute ((R c).ambient r) (a.W f t)
  right : ∀ c (f : Line), tsupport f ⊆ Ioi c → ∀ r t, Commute ((L c).ambient r) (a.W f t)
  cyclic : ∀ c, Dense (↑(Submodule.span ℂ {z | ∃ V ∈ (R c).alg,
    V (j.toContinuousLinearMap.adjoint Ω.1) = z}) : Set K)

variable {a} (p : Stable j E) (l : Lines a S T)

def Lines.cuts (l : Lines a S T) (p : Stable j E) :
    Cuts (compact (p.field h.J)) (sector j E).subtypeₗᵢ j S T where
  L := l.L
  R := l.R
  dual := l.dual
  W := a.W
  gen f := ⟨a.inverse f, fun x ↦ ⟨_, a.derivative f (into j E x), rfl⟩⟩
  left := l.left
  right := l.right

variable (a)

omit [CompleteSpace K] in
theorem Action.ground (tr : CurrentGraph.Translation h a.motion) (x : E)
    (fixed : ∀ t, a.motion.T t x = x) : ∃ z : ℂ, x = z • Ω := by
  have eq := (CurrentGraph.form h a.motion tr).ground fixed
  refine ⟨x.1 0,Subtype.ext ?_⟩
  rw [Submodule.coe_smul_of_tower, a.vacuum]
  exact CurrentZero.vacuum (h.energy x) eq

def Action.restricted (p : Stable j E) (base : p.cut Ω = Ω) :
    Motion (compact (p.field h.J)) (p.project Ω) :=
  p.motion a.motion base (fun t ↦ a.reduces p (shift t)) (fun n ↦ a.reduces p (dilation n))

theorem Action.restricted_ground (p : Stable j E) (base : p.cut Ω = Ω)
    (tr : CurrentGraph.Translation h a.motion) (x : sector j E)
    (fixed : ∀ t, (a.restricted p base).T t x = x) : ∃ z : ℂ, x = z • p.project Ω := by
  have hv : ∀ t, a.motion.T t (into j E x) = into j E x := fun t ↦
    (p.include_restrict _ (a.reduces p (shift t)) x).symm.trans (congrArg (into j E) (fixed t))
  obtain ⟨z,hz⟩ := a.ground tr _ hv
  refine ⟨z,(into j E).injective ?_⟩
  rw [map_smul, show into j E (p.project Ω) = Ω from base, hz]

/-- Every input used by the local commutator proof is constructed
from the ambient data, including the form estimate and vacuum line. -/
def restricted (l : Lines a S T) (p : Stable j E) (base : p.cut Ω = Ω)
    (tr : CurrentGraph.Translation h a.motion) :
    CurrentDirect.Local (compact (p.field h.J)) (p.project Ω) (sector j E).subtypeₗᵢ j S T where
  cuts := l.cuts p
  cyclic := l.cyclic
  motion := a.restricted p base
  graph := p.graph base (CurrentGraph.graph h a.motion a.vacuum tr)
    ((CurrentGraph.form h a.motion tr).contract p (fun t ↦ a.reduces p (shift t)))
  unit := by
    rw [← (into j E).norm_map, show into j E (p.project Ω) = Ω from base]
    change ‖Ω.1‖ = 1
    rw [a.vacuum, CurrentFock.basis, lp.norm_single (by norm_num), norm_one]
  fixed := a.restricted_ground p base tr
  J := p.field h.J
  compact _ := rfl
  fourier := p.bound h.J h.fourier

end
end AreaAlgebra.CurrentNet
