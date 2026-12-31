import AreaAlgebra.CurrentFlow

/-!
# Projecting the affine stress action

The current transformation is imposed in the ambient space only.
We commute the stress flow through the orthogonal projection, obtain
the normalized scalar shift and derive the compressed transformation
laws consumed by the first-difference argument.
-/

namespace AreaAlgebra.CurrentProjected
open CurrentFlow

variable {F G H K B : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]

/-- The factor ρ converts a normalized current to a raw compression.
J is an unbounded field represented only by its values on the specified
vectors. No linearity or continuity on the ambient space is used. -/
structure Data (P : B →L[ℂ] B) (ρ : ℝ) (l : Transport F G)
    (o : Orbit G H B) (r : Orbit G K B) (Ω : H) (Ψ : K)
    (C A : F → Module.End ℂ H) where
  U : ℕ → B →ₗᵢ[ℂ] B
  J : G → B → B
  common : o.i Ω = r.i Ψ
  vacuum : P (o.i Ω) = o.i Ω
  reduce : ∀ n v, P (U n v) = U n (P v)
  restrict : ∀ n v, U n (o.i v) = o.V n v
  state : ∀ n, o.i (o.state n) = U n (o.i Ω)
  initial : ∀ g, J g (o.i Ω) = r.i (r.j g)
  normalized : ∀ g, P (r.i (r.j g)) = ρ • o.i (o.j g)
  positive : ∀ f x, P (J (l.pos f) (o.i x)) = ρ • o.i (C f x)
  negative : ∀ f x, P (J (l.neg f) (o.i x)) = ρ • o.i (A f x)
  create : ∀ n f, J (l.pos f) (U n (o.i Ω)) =
    U n (r.i (r.j (l.create n f).1) + ((ρ : ℂ) * (l.create n f).2) • o.i Ω)
  annihilate : ∀ n f, J (l.neg f) (U n (o.i Ω)) =
    U n (r.i (r.j (l.annihilate n f).1) + ((ρ : ℂ) * (l.annihilate n f).2) • o.i Ω)

variable {P : B →L[ℂ] B} {ρ : ℝ} {l : Transport F G}
  {o : Orbit G H B} {r : Orbit G K B} {Ω : H} {Ψ : K}
  {C A : F → Module.End ℂ H}
  (s : Data P ρ l o r Ω Ψ C A)

include s in
theorem Data.fixed (n : ℕ) : P (o.i (o.state n)) = o.i (o.state n) := by
  rw [s.state, s.reduce, s.vacuum]

/-- Project any transported vacuum current together with its shift.
Only the nonzero factor in front of the current is cancelled. -/
theorem Data.transport (pos : 0 < ρ) (n : ℕ) (g : G) (w : G × ℂ)
    (X : Module.End ℂ H) (comp : ∀ x, P (s.J g (o.i x)) = ρ • o.i (X x))
    (law : s.J g (s.U n (o.i Ω)) =
      s.U n (r.i (r.j w.1) + ((ρ : ℂ) * w.2) • o.i Ω)) :
    o.i (X (o.state n)) = o.V n (o.shift Ω w) := by
  apply smul_right_injective B pos.ne'
  dsimp only
  rw [← comp, s.state, law, s.reduce, map_add, s.normalized, map_smul P, s.vacuum,
    ← s.restrict, Orbit.shift]
  simp only [← Complex.coe_smul, map_smul, map_add, smul_add, mul_smul]

include s in
/-- Derive the compressed initial labels, centering and both transported
identities from the ambient field, with the same shift as the free flow. -/
theorem Data.laws {C' A' : F → Module.End ℂ K}
    (symP : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y))
    (free : Laws l r Ψ C' A') (pos : 0 < ρ) : Laws l o Ω C A := by
  constructor
  · rw [← o.i.inner_map_map, s.common, r.i.inner_map_map, free.unit]
  · intro g
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr pos.ne')
    rw [mul_zero, ← o.i.inner_map_map, ← inner_smul_right, Complex.coe_smul, ← s.normalized,
      ← symP, s.vacuum, s.common, r.i.inner_map_map, free.centered]
  · intro f
    apply o.i.injective
    apply smul_right_injective B pos.ne'
    dsimp only
    rw [← s.positive, s.initial, s.normalized]
  · intro f
    apply o.i.injective
    apply smul_right_injective B pos.ne'
    dsimp only
    rw [← s.negative, s.initial, s.normalized]
  · intro n
    rw [s.state, s.restrict]
  · exact fun n f ↦ s.transport pos n _ _ _ (s.positive f) (s.create n f)
  · exact fun n f ↦ s.transport pos n _ _ _ (s.negative f) (s.annihilate n f)

end AreaAlgebra.CurrentProjected
