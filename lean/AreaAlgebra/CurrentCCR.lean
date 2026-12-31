import AreaAlgebra.CurrentTransfer

/-!
# Scalar commutators on the invariant domain

H can be the smooth domain equipped with the ambient norm. Given real scalar
commutators, take one field limit at a time and keep the other
adjoint fixed. No continuity of
unbounded operators or joint convergence of their products is used.
-/

open Filter Topology Set
namespace AreaAlgebra.CurrentCCR

variable {H E F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {X Y Z : Module.End ℂ H} {Ω : H}

/-- Formal adjoints on the common domain. -/
def Adj (X Y : Module.End ℂ H) : Prop :=
  ∀ x y, inner ℂ (X x) y = inner ℂ x (Y y)

theorem Adj.flip (h : Adj X Y) : Adj Y X := by
  intro x y
  rw [← inner_conj_symm, ← h, inner_conj_symm]

/-- The commutator is a scalar on the full domain. -/
def Scalar (X Y : Module.End ℂ H) : Prop :=
  ∃ z : ℂ, ∀ v, X (Y v) - Y (X v) = z • v

theorem Scalar.swap (h : Scalar X Y) : Scalar Y X := by
  obtain ⟨z,hz⟩ := h
  exact ⟨-z, fun v ↦ by rw [neg_smul, ← hz, neg_sub]⟩

/-- Algebraic complexification before approximation by real compact tests. -/
theorem onSpan {Y₀ : E → Module.End ℂ H}
    (h : ∀ e, Scalar (Y₀ e) Y) (hx : X ∈ Submodule.span ℂ (range Y₀)) :
    Scalar X Y := by
  induction hx using Submodule.span_induction with
  | mem u hu => obtain ⟨e,rfl⟩ := hu; exact h e
  | zero => exact ⟨0, fun v ↦ by simp⟩
  | add u w _ _ hu hw =>
    obtain ⟨z,hz⟩ := hu
    obtain ⟨b,hb⟩ := hw
    refine ⟨z+b, fun v ↦ ?_⟩
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add, add_smul, ← hz, ← hb]
    abel
  | smul a u _ hu =>
    obtain ⟨z,hz⟩ := hu
    refine ⟨a*z, fun v ↦ ?_⟩
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ← smul_sub, hz, mul_smul]

/-- Approximation is pointwise on the common smooth domain, as supplied
by the current energy bound and truncation of Schwartz functions. -/
def Approx (Y₀ : E → Module.End ℂ H) (X : Module.End ℂ H) : Prop :=
  ∃ x : ℕ → Module.End ℂ H, (∀ n, x n ∈ Submodule.span ℂ (range Y₀)) ∧
    ∀ v, Tendsto (fun n ↦ x n v) atTop (𝓝 (X v))

/-- The coefficient is obtained by testing at one unit vector. Only
the fixed operator Y is moved to the other side of a pairing. -/
theorem extend {Y₀ : E → Module.End ℂ H} (unit : inner ℂ Ω Ω = 1)
    (hy : Adj Y Z) (h : ∀ e, Scalar (Y₀ e) Y)
    (hx : Approx Y₀ X) : Scalar X Y := by
  obtain ⟨x, mem, lim⟩ := hx
  let k (A : Module.End ℂ H) (v : H) := A (Y v) - Y (A v)
  have pair (v w : H) :
      Tendsto (fun n ↦ inner ℂ w (k (x n) v)) atTop (𝓝 (inner ℂ w (k X v))) := by
    simp only [k, inner_sub_right, ← hy.flip _ _]
    exact (tendsto_const_nhds.inner (lim (Y v))).sub (tendsto_const_nhds.inner (lim v))
  refine ⟨inner ℂ Ω (k X Ω), fun v ↦ ?_⟩
  apply ext_inner_left ℂ
  intro w
  rw [inner_smul_right]
  apply tendsto_nhds_unique (pair v w)
  refine ((pair Ω Ω).mul_const (inner ℂ w v)).congr' (Eventually.of_forall fun n ↦ ?_)
  obtain ⟨z,hz⟩ := onSpan h (mem n)
  simp only [k, hz, inner_smul_right, unit, mul_one]

/-- On positive frequencies the coefficient is fixed by the vacuum
two-point function and the annihilation property. -/
theorem coefficient (unit : inner ℂ Ω Ω = 1) (vac : X Ω = 0)
    (adj : Adj Z X) (h : Scalar X Y) (v : H) :
    X (Y v) = Y (X v) + inner ℂ (Z Ω) (Y Ω) • v := by
  obtain ⟨z, hz⟩ := h
  have he : inner ℂ (Z Ω) (Y Ω) = z := by
    have e := hz Ω
    rw [vac, map_zero, sub_zero] at e
    rw [adj, e, inner_smul_right, unit, mul_one]
  rw [he, ← hz v]
  abel

/-- Positive and negative frequency smearings are graph limits of
complex linear combinations of real compact smearings. -/
structure Modes (Y₀ : E → Module.End ℂ H) (F : Type*) where
  C : F → Module.End ℂ H
  A : F → Module.End ℂ H
  adj : ∀ f, Adj (C f) (A f)
  pos : ∀ f, Approx Y₀ (C f)
  neg : ∀ f, Approx Y₀ (A f)

/-- Derive the CCR, including its normalization, from real scalar
commutators. This is the field consumed by the stress comparison. -/
def Modes.field {Y₀ : E → Module.End ℂ H} (m : Modes Y₀ F)
    (unit : inner ℂ Ω Ω = 1) (vac : ∀ f, m.A f Ω = 0)
    (sym : ∀ e, Adj (Y₀ e) (Y₀ e))
    (h : ∀ e e', Scalar (Y₀ e) (Y₀ e')) : CurrentTransfer.Field F H where
  Ω := Ω
  C := m.C
  A := m.A
  vac := vac
  adj := m.adj
  ccr := by
    intro f g
    apply coefficient unit (vac f) (m.adj f)
    refine extend unit (m.adj g) (fun e ↦ ?_) (m.neg f)
    exact (extend unit (sym e) (fun k ↦ h k e) (m.pos g)).swap

end AreaAlgebra.CurrentCCR
