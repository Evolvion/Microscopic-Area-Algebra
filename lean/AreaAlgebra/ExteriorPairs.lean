import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniqueness from nonnegative exterior pulses

The pair map below models G^(-1/2) W on exterior test functions.
Locality supplies reality of the diagonal pairing. Positive-frequency
uniqueness supplies the complex closure assertion for each sector.
The proof starts with real measurements only on the positive cone.
-/

open Set

namespace AreaAlgebra.ExteriorPairs

variable {V H : Type*} [AddCommGroup V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {P : Set V} {W : V →+ V →+ H} {x : H}

/-- Real data on sums fix all complex pairings on the positive cone. -/
theorem polarize (add : ∀ a ∈ P, ∀ b ∈ P, a+b ∈ P)
    (symm : ∀ a b, W a b = W b a)
    (reality : ∀ a ∈ P, (inner ℂ x (W a a)).im = 0)
    (data : ∀ a ∈ P, -4 * (inner ℂ x (W a a)).re = 0) :
    ∀ a ∈ P, ∀ b ∈ P, inner ℂ x (W a b) = 0 := by
  have hd (a : V) (ha : a ∈ P) : inner ℂ x (W a a) = 0 := by
    exact Complex.ext (by rw [Complex.zero_re]; linarith [data a ha])
      (by rw [Complex.zero_im]; exact reality a ha)
  intro a ha b hb
  have hs := hd (a+b) (add a ha b hb)
  rw [map_add W, AddMonoidHom.add_apply, map_add, map_add, symm b a, inner_add_right,
    inner_add_right, inner_add_right, hd a ha, hd b hb, zero_add, add_zero, ← two_mul] at hs
  exact (mul_eq_zero.mp hs).resolve_left two_ne_zero

theorem differences (generate : ∀ g, ∃ a ∈ P, ∃ b ∈ P, g = a-b)
    (h : ∀ a ∈ P, ∀ b ∈ P, inner ℂ x (W a b) = 0) :
    ∀ a b, inner ℂ x (W a b) = 0 := by
  intro a b
  obtain ⟨p,hp,q,hq,rfl⟩ := generate a
  obtain ⟨r,hr,s,hs,rfl⟩ := generate b
  rw [map_sub W, AddMonoidHom.sub_apply, map_sub, map_sub, inner_sub_right,
    inner_sub_right, inner_sub_right, h p hp r hr, h p hp s hs, h q hq r hr,
    h q hq s hs, sub_zero, sub_zero]

/-- Passing to the complex span would be unjustified from the real
parts alone. Reality is used before this step. -/
theorem unique (add : ∀ a ∈ P, ∀ b ∈ P, a+b ∈ P)
    (symm : ∀ a b, W a b = W b a)
    (generate : ∀ g, ∃ a ∈ P, ∃ b ∈ P, g = a-b)
    (reality : ∀ a ∈ P, (inner ℂ x (W a a)).im = 0)
    (data : ∀ a ∈ P, -4 * (inner ℂ x (W a a)).re = 0)
    {y : H} (hy : y ∈ closure (↑(Submodule.span ℂ
      (Set.range fun p : V × V ↦ W p.1 p.2)) : Set H)) :
    inner ℂ x y = 0 := by
  have hp := differences generate (polarize add symm reality data)
  have hc : IsClosed {z : H | inner ℂ x z = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  refine (closure_minimal (s := (↑(Submodule.span ℂ
    (Set.range fun p : V × V ↦ W p.1 p.2)) : Set H)) ?_ hc) hy
  intro z hz
  change inner ℂ x z = 0
  induction hz using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨a,b⟩,rfl⟩ := hu
    exact hp a b
  | zero => exact inner_zero_right _
  | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
  | smul a b _ hb => rw [inner_smul_right, hb, mul_zero]

/-- The extra factor from dividing tensor products by √(p+q)
is absorbed by the stronger one-variable weights. -/
theorem productWeight {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p^3*q^3/(p+q) ≤ (p^3+p^2)*(q^3+q^2) := by
  rw [div_le_iff₀ (by positivity)]
  have he : (p^3+p^2)*(q^3+q^2)*(p+q) - p^3*q^3 =
      p^2*q^2*(p^2*q+p*q^2+p^2+p*q+q^2+p+q) := by ring
  exact sub_nonneg.mp (he.symm ▸ (by positivity : 0 ≤
      p^2*q^2*(p^2*q+p*q^2+p^2+p*q+q^2+p+q)))

theorem uniform {D Δ C K m t : ℝ} (hc : 0 < C) (hk : 0 < K) (hm : 0 < m)
    (ht : 0 ≤ t) (hd : |D| ≤ C*t*m^2) (hs : K*m^2 ≤ Δ) :
    |D|/Δ ≤ C/K*t := by
  have hp : 0 < Δ := lt_of_lt_of_le (by positivity) hs
  rw [div_le_iff₀ hp]
  exact hd.trans ((show C*t*m^2 = C/K*t*(K*m^2) by field_simp).le.trans
    (mul_le_mul_of_nonneg_left hs (by positivity)))

end AreaAlgebra.ExteriorPairs
