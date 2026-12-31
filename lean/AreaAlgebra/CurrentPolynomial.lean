import AreaAlgebra.CurrentConvolution
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Polynomial multipliers for the current commutator

In Appendix H.1 the first coordinate difference and the alternating
remainder use the same polynomial sequence. Approximate the second
derivative uniformly on an interval, then choose the two primitives
to match the test and its first derivative at the left endpoint.
Multiplication by either fixed test gives compactly supported errors.
-/

open Filter Topology Set
namespace AreaAlgebra.CurrentPolynomial
open CurrentAverage CurrentForm CurrentConvolution

/-- A real polynomial primitive can have any prescribed initial value. -/
theorem primitive (p : Polynomial ℝ) (l a : ℝ) :
    ∃ P : Polynomial ℝ, P.derivative = p ∧ P.eval l = a := by
  have int : ∃ q : Polynomial ℝ, q.derivative = p := by
    induction p using Polynomial.induction_on' with
    | add f g hf hg =>
      obtain ⟨F,hF⟩ := hf
      obtain ⟨G,hG⟩ := hg
      exact ⟨F + G, by rw [Polynomial.derivative_add, hF, hG]⟩
    | monomial n r =>
      refine ⟨Polynomial.monomial (n+1) (r / ((n:ℝ)+1)), ?_⟩
      rw [Polynomial.derivative_monomial, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
        div_mul_cancel₀ _ (by positivity)]
  obtain ⟨q,hq⟩ := int
  refine ⟨q + Polynomial.C (a - q.eval l), ?_, ?_⟩
  · rw [Polynomial.derivative_add, hq, Polynomial.derivative_C, add_zero]
  · rw [Polynomial.eval_add, Polynomial.eval_C, add_sub_cancel]

/-- A sequence of polynomial approximants in the uniform norm. -/
theorem weierstrass (l r : ℝ) (f : C(↥(Icc l r), ℝ)) :
    ∃ p : ℕ → Polynomial ℝ,
      Tendsto (fun n ↦ (p n).toContinuousMapOn (Icc l r)) atTop (𝓝 f) := by
  choose p hp using fun n : ℕ ↦
    exists_polynomial_near_continuousMap l r f (1 / ((n:ℝ) + 1)) (by positivity)
  exact ⟨p, tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ (hp n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)⟩

variable {E : Type*} [NonUnitalCommRing E] [Module ℝ E]
    {X d : Module.End ℝ E} {b : Tests E} {l r : ℝ}

/-- The error in the primitive is at most the interval length times
the uniform error of the derivative, as the initial values agree. -/
theorem integrate (s : Smooth b X d) (f : E) (hlr : l ≤ r)
    {p : ℕ → Polynomial ℝ}
    (hp : Tendsto (fun n ↦ (p n).toContinuousMapOn (Icc l r)) atTop
      (𝓝 (s.restrict (Icc l r) (d f)))) :
    ∃ P : ℕ → Polynomial ℝ, (∀ n, (P n).derivative = p n) ∧
      Tendsto (fun n ↦ (P n).toContinuousMapOn (Icc l r)) atTop
        (𝓝 (s.restrict (Icc l r) f)) := by
  choose P hP h0 using fun n ↦ primitive (p n) l (b.eval f l)
  have lim := (tendsto_iff_norm_sub_tendsto_zero.mp hp).mul_const (r-l)
  rw [zero_mul] at lim
  refine ⟨P,hP,tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) lim)⟩
  let M := ‖(p n).toContinuousMapOn (Icc l r) - s.restrict (Icc l r) (d f)‖
  have hM : 0 ≤ M := norm_nonneg _
  apply (ContinuousMap.norm_le _ (mul_nonneg hM (sub_nonneg.mpr hlr))).mpr
  intro t
  let e := fun x ↦ (P n).eval x - b.eval f x
  let e' := fun x ↦ (p n).eval x - b.eval (d f) x
  have der (x : ℝ) : HasDerivAt e (e' x) x := by
    have h := (P n).hasDerivAt x
    rw [hP] at h
    exact h.sub (s.deriv f x)
  have bound (x : ℝ) (hx : x ∈ Ico l r) : ‖e' x‖ ≤ M :=
    ((p n).toContinuousMapOn (Icc l r) - s.restrict (Icc l r) (d f)).norm_coe_le_norm
      ⟨x,Ico_subset_Icc_self hx⟩
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x _ ↦ (der x).hasDerivWithinAt) bound t t.property
  have hz : e l = 0 := sub_eq_zero.mpr (h0 n)
  rw [hz, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right t.property.2 _) hM)

/-- Uniform simultaneous approximation of the test and its first
two derivatives by one sequence of genuine real polynomials. -/
theorem uniform (s : Smooth b X d) (f : E) (hlr : l ≤ r) :
    ∃ p : ℕ → Polynomial ℝ,
      Tendsto (fun n ↦ (p n).toContinuousMapOn (Icc l r)) atTop
        (𝓝 (s.restrict (Icc l r) f)) ∧
      Tendsto (fun n ↦ (p n).derivative.toContinuousMapOn (Icc l r)) atTop
        (𝓝 (s.restrict (Icc l r) (d f))) ∧
      Tendsto (fun n ↦ (p n).derivative.derivative.toContinuousMapOn (Icc l r)) atTop
        (𝓝 (s.restrict (Icc l r) (d (d f)))) := by
  obtain ⟨p₂,h₂⟩ := weierstrass l r (s.restrict (Icc l r) (d (d f)))
  obtain ⟨p₁,e₁,h₁⟩ := integrate s (d f) hlr h₂
  obtain ⟨p,e,h⟩ := integrate s f hlr h₁
  refine ⟨p,h,?_⟩
  simp only [e,e₁]
  exact ⟨h₁,h₂⟩

/-- The multiplier acts by powers of the coordinate endomorphism,
as in the definition of PolynomialLimits. -/
noncomputable def act (X : Module.End ℝ E) (p : ℕ → Polynomial ℝ) (v : E) : ℕ → E :=
  polynomial X (fun n ↦ (p n).coeff) (fun n ↦ Finset.range ((p n).natDegree+1)) v

theorem actEval (s : Smooth b X d) (p : ℕ → Polynomial ℝ) (v : E) (n : ℕ) (x : ℝ) :
    b.eval (act X p v n) x = (p n).eval x * b.eval v x := by
  let e : E →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ b.eval u x
      map_add' := fun u w ↦ s.add u w x
      map_smul' := fun a u ↦ s.smul a u x }
  have power (i : ℕ) : e ((X^i) v) = x^i * b.eval v x := by
    induction i with
    | zero => rw [pow_zero, Module.End.one_apply, pow_zero, one_mul]; rfl
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply, pow_succ' x, mul_assoc, ← ih]
      exact s.coord _ x
  change e (act X p v n) = _
  rw [act, polynomial, map_sum, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  simp only [map_smul, smul_eq_mul, power, mul_assoc]

variable {K : Set ℝ}

/-- The product rule on a compact set for an unrestricted C² multiplier.
This is used for both polynomials and the original test. -/
structure Expansion (s : Smooth b X d) (K : Set ℝ) (u v : E)
    (A B F : C(↥K, ℝ)) : Prop where
  value : s.restrict K u = A * s.restrict K v
  deriv : s.restrict K (d u) = B * s.restrict K v + A * s.restrict K (d v)
  second : s.restrict K (d (d u)) =
    (F * s.restrict K v + B * s.restrict K (d v)) +
    (B * s.restrict K (d v) + A * s.restrict K (d (d v)))

theorem expand (s : Smooth b X d) {u v : E} (a a' a'' : ℝ → ℝ)
    (repr : ∀ x, b.eval u x = a x * b.eval v x)
    (ha : ∀ x, HasDerivAt a (a' x) x) (hb : ∀ x, HasDerivAt a' (a'' x) x)
    (A B F : C(↥K, ℝ)) (va : ∀ x : K, A x = a x)
    (vb : ∀ x : K, B x = a' x) (vf : ∀ x : K, F x = a'' x) :
    Expansion s K u v A B F := by
  have der (x : ℝ) :
      b.eval (d u) x = a' x * b.eval v x + a x * b.eval (d v) x := by
    have hu := s.deriv u x
    have he : b.eval u = a * b.eval v := funext repr
    rw [he] at hu
    exact hu.unique ((ha x).mul (s.deriv v x))
  have second (x : ℝ) : b.eval (d (d u)) x =
      (a'' x * b.eval v x + a' x * b.eval (d v) x) +
      (a' x * b.eval (d v) x + a x * b.eval (d (d v)) x) := by
    have hu := s.deriv (d u) x
    have he : b.eval (d u) = a' * b.eval v + a * b.eval (d v) := funext der
    rw [he] at hu
    exact hu.unique (((hb x).mul (s.deriv v x)).add ((ha x).mul (s.deriv (d v) x)))
  constructor
  · ext x
    rw [ContinuousMap.mul_apply, va]
    exact repr x
  · ext x
    simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, va, vb]
    exact der x
  · ext x
    simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, va, vb, vf]
    exact second x

variable [CompactSpace ↥K]

/-- Uniform convergence of the three product terms on the compact
interval follows in the Banach algebra of continuous functions. -/
theorem products (s : Smooth b X d) (mul : ∀ f g x, b.eval (f*g) x = b.eval f x * b.eval g x)
    (a v : E) (p : ℕ → Polynomial ℝ)
    (h₀ : Tendsto (fun n ↦ (p n).toContinuousMapOn K) atTop (𝓝 (s.restrict K a)))
    (h₁ : Tendsto (fun n ↦ (p n).derivative.toContinuousMapOn K) atTop
      (𝓝 (s.restrict K (d a))))
    (h₂ : Tendsto (fun n ↦ (p n).derivative.derivative.toContinuousMapOn K) atTop
      (𝓝 (s.restrict K (d (d a))))) :
    Tendsto (fun n ↦ s.restrict K (act X p v n)) atTop (𝓝 (s.restrict K (a*v))) ∧
    Tendsto (fun n ↦ s.restrict K (d (act X p v n))) atTop (𝓝 (s.restrict K (d (a*v)))) ∧
    Tendsto (fun n ↦ s.restrict K (d (d (act X p v n)))) atTop
      (𝓝 (s.restrict K (d (d (a*v))))) := by
  have terms (n : ℕ) := expand s (fun x ↦ (p n).eval x)
    (fun x ↦ (p n).derivative.eval x) (fun x ↦ (p n).derivative.derivative.eval x)
    (actEval s p v n) (p n).hasDerivAt (p n).derivative.hasDerivAt
    ((p n).toContinuousMapOn K) ((p n).derivative.toContinuousMapOn K)
    ((p n).derivative.derivative.toContinuousMapOn K) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have target := expand s (b.eval a) (b.eval (d a)) (b.eval (d (d a)))
    (mul a v) (s.deriv a) (s.deriv (d a))
    (s.restrict K a) (s.restrict K (d a)) (s.restrict K (d (d a)))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have e₀ (n : ℕ) := (terms n).value
  have e₁ (n : ℕ) := (terms n).deriv
  have e₂ (n : ℕ) := (terms n).second
  simp only [e₀, e₁, e₂, target.value, target.deriv, target.second]
  exact ⟨h₀.mul_const _, (h₁.mul_const _).add (h₀.mul_const _),
    ((h₂.mul_const _).add (h₁.mul_const _)).add ((h₁.mul_const _).add (h₀.mul_const _))⟩

variable {q : E → ℝ} {u : ℕ → E} {v : E}

/-- A common support lets uniform convergence control the original
seminorm in the current estimate. -/
theorem seminormLimit (s : Smooth b X d) (hq : ∀ w, 0 ≤ q w) (l2 : L2Control b q)
    (hu : ∀ n, Supported b K (u n)) (hv : Supported b K v)
    (conv : Tendsto (fun n ↦ s.restrict K (u n)) atTop (𝓝 (s.restrict K v))) :
    Tendsto (fun n ↦ q (u n - v)) atTop (𝓝 0) := by
  obtain ⟨B,_,bound⟩ := supControl hq l2 (K := K) (isCompact_iff_compactSpace.mpr inferInstance)
  have lim := (tendsto_iff_norm_sub_tendsto_zero.mp conv).const_mul B
  rw [mul_zero] at lim
  refine squeeze_zero (fun n ↦ hq _) (fun n ↦ ?_) lim
  have supp : Supported b K (u n - v) := (s.space K).sub_mem (hu n) hv
  rw [← map_sub]
  exact bound _ supp _ (norm_nonneg _) (fun x hx ↦
    (s.restrict K (u n - v)).norm_coe_le_norm ⟨x,hx⟩)

/-- Convergence for the value and derivative also suffices after
multiplication by the coordinate, since d(Xu) = u + X(du). -/
theorem graphPair (s : Smooth b X d) (hq : ∀ w, 0 ≤ q w) (l2 : L2Control b q)
    (hu : ∀ n, Supported b K (u n)) (hv : Supported b K v)
    (h₀ : Tendsto (fun n ↦ s.restrict K (u n)) atTop (𝓝 (s.restrict K v)))
    (h₁ : Tendsto (fun n ↦ s.restrict K (d (u n))) atTop (𝓝 (s.restrict K (d v)))) :
    GraphLimit q d u v ∧ GraphLimit q d (fun n ↦ X (u n)) (X v) := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have graph {w : ℕ → E} {z : E} (hw : ∀ n, Supported b K (w n)) (hz : Supported b K z)
      (c₀ : Tendsto (fun n ↦ s.restrict K (w n)) atTop (𝓝 (s.restrict K z)))
      (c₁ : Tendsto (fun n ↦ s.restrict K (d (w n))) atTop (𝓝 (s.restrict K (d z)))) :
      GraphLimit q d w z := by
    refine ⟨seminormLimit s hq l2 hw hz c₀, ?_⟩
    simp only [map_sub]
    exact seminormLimit s hq l2 (u := fun n ↦ d (w n))
      (fun n ↦ supportedDerivative s hK (hw n)) (supportedDerivative s hK hz) c₁
  have support {w : E} (h : Supported b K w) : Supported b K (X w) := by
    intro x hx
    rw [s.coord, h _ hx, mul_zero]
  let A : C(↥K, ℝ) := ⟨Subtype.val,continuous_subtype_val⟩
  have val (w : E) : s.restrict K (X w) = A * s.restrict K w := by
    ext x
    exact s.coord w x
  have der (w : E) : s.restrict K (d (X w)) = s.restrict K w + A * s.restrict K (d w) := by
    ext x
    change b.eval (d (X w)) x = b.eval w x + (x:ℝ) * b.eval (d w) x
    have hx : b.eval (X w) = id * b.eval w := funext (s.coord w)
    have h := s.deriv (X w) x
    rw [hx] at h
    simpa only [one_mul, id_eq] using h.unique ((hasDerivAt_id (x:ℝ)).mul (s.deriv w x))
  refine ⟨graph hu hv h₀ h₁, graph (w := fun n ↦ X (u n))
    (fun n ↦ support (hu n)) (support hv) ?_ ?_⟩
  · simp only [val]
    exact h₀.const_mul A
  · simp only [der]
    exact h₀.add (h₁.const_mul A)

/-- A single interval contains both supports, including when one or
both tests vanish. -/
theorem commonInterval (s : Smooth b X d) (f g : E) :
    ∃ l r : ℝ, l ≤ r ∧ Supported b (Icc l r) f ∧ Supported b (Icc l r) g := by
  have hc := (s.compact f).isCompact.union (s.compact g).isCompact
  obtain ⟨a,ha⟩ := hc.bddBelow
  obtain ⟨r,hr⟩ := hc.bddAbove
  have inSet {x : ℝ} (h : x ∈ tsupport (b.eval f) ∪ tsupport (b.eval g)) :
      x ∈ Icc (min a r) r := ⟨(min_le_left _ _).trans (ha h),hr h⟩
  refine ⟨min a r,r,min_le_right _ _,?_,?_⟩
  · intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun h ↦ hx (inSet (.inl h)))
  · intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun h ↦ hx (inSet (.inr h)))

/-- All four graph limits used in the classification of the vacuum
commutator follow from smooth compact test properties and L² control.
Both slots have the same polynomial sequence. -/
theorem polynomialLimits (s : Smooth b X d)
    (mul : ∀ f g x, b.eval (f*g) x = b.eval f x * b.eval g x)
    (hq : ∀ w, 0 ≤ q w) (l2 : L2Control b q) : PolynomialLimits q X d := by
  intro a f g
  obtain ⟨l,r,hlr,hf,hg⟩ := commonInterval s f g
  obtain ⟨p,h₀,h₁,h₂⟩ := uniform s a hlr
  refine ⟨fun n ↦ (p n).coeff, fun n ↦ Finset.range ((p n).natDegree+1), ?_⟩
  intro w hw L hL
  have supp : Supported b (Icc l r) w := hw.elim (fun h ↦ h.symm ▸ hf) (fun h ↦ h.symm ▸ hg)
  have uSupp (n : ℕ) : Supported b (Icc l r) (act X p w n) := by
    intro x hx
    rw [actEval s, supp _ hx, mul_zero]
  have vSupp : Supported b (Icc l r) (a*w) := by
    intro x hx
    rw [mul, supp _ hx, mul_zero]
  obtain ⟨e₀,e₁,e₂⟩ := products s mul a w p h₀ h₁ h₂
  have x := graphPair s hq l2 uSupp vSupp e₀ e₁
  have y := graphPair s hq l2 (u := fun n ↦ d (act X p w n))
    (fun n ↦ supportedDerivative s isCompact_Icc (uSupp n))
    (supportedDerivative s isCompact_Icc vSupp) e₁ e₂
  rcases hL with rfl | rfl | rfl | rfl
  · exact x.1
  · exact x.2
  · exact y.1
  · exact y.2

end AreaAlgebra.CurrentPolynomial
