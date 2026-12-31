import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Geometric consequences in a *real* Hilbert space, also applicable to
the realification of Fock space. Wave propagation, the coherent expansion
and identification of the spectral modes are separate analytic inputs.
-/

open Finset
namespace AreaAlgebra.Geometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A functional annihilating the two even subspaces is invariant under
the product of the reflections. Once its autocorrelation vanishes at some
iterate (Huygens), it vanishes. No spectral representation is required. -/
theorem oneParent (v : H) (child parent : H → H) (m : ℕ)
    (hc : ∀ y, inner ℝ v (y + child y) = 0)
    (hp : ∀ y, inner ℝ v (y + parent y) = 0)
    (propagation : inner ℝ v ((parent ∘ child)^[m] v) = 0) :
    v = 0 := by
  have inv (y : H) : inner ℝ v ((parent ∘ child) y) = inner ℝ v y := by
    have h₁ := hc y
    have h₂ := hp (child y)
    rw [inner_add_right] at h₁ h₂
    simp only [Function.comp_apply]
    linarith
  have iter (n : ℕ) : inner ℝ v ((parent ∘ child)^[n] v) = inner ℝ v v := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', inv, ih]
  rw [iter] at propagation
  exact inner_self_eq_zero.mp propagation

/-- Two upper tests and the Fourier lag bound give a sharp local coefficient.
E is the least extension energy and G is the excess on the test data. -/
theorem localStability (G E Z pp pm c ε : ℝ)
    (hG : 0 ≤ G) (hE : 0 ≤ E) (hc : c < 1) (hε : 0 ≤ ε)
    (hCS : G^2 ≤ E*Z) (hframe : (1-c)*Z ≤ pp + pm)
    (hp : pp ≤ ε*G) (hm : pm ≤ ε*G) :
    G ≤ 2*ε*E/(1-c) := by
  rcases hG.eq_or_lt with h | h
  · rw [← h]
    have hh := sub_pos.mpr hc
    positivity
  · have hh := sub_pos.mpr hc
    apply (le_div_iff₀ hh).mpr
    apply le_of_mul_le_mul_right _ h
    nlinarith only [mul_le_mul_of_nonneg_left hCS hh.le,
      mul_le_mul_of_nonneg_left (hframe.trans (add_le_add hp hm)) hE]

/-- The measured first Fourier coefficient is bounded by the largest
sampled cosine, when the quadrature identities and positivity hold. -/
theorem sampledLag {ι : Type*} (s : Finset ι) (p cos : ι → ℝ)
    (c lag mass : ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hc : ∀ i ∈ s, cos i ≤ c)
    (h₀ : (∑ i ∈ s, p i) = mass)
    (h₁ : (∑ i ∈ s, p i * cos i) = lag) :
    lag ≤ c * mass := by
  rw [← h₁, ← h₀, mul_sum]
  exact sum_le_sum fun i hi ↦ by
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left (hc i hi) (hp i hi)

/-- Bessel's inequality for the four-preparation contrast. Here v is
the centered area applied to the purified reference. -/
theorem contrast {ι : Type*} (s : Finset ι) (u : ι → H) (v : H) (r : ι → ℝ)
    (hu : Orthonormal ℝ u)
    (hr : ∀ i ∈ s, inner ℝ (u i) v = -(r i)/2) :
    (∑ i ∈ s, (r i)^2)/4 ≤ ‖v‖^2 := by
  apply le_trans _ (hu.sum_inner_products_le (s := s) v)
  rw [sum_div]
  refine sum_le_sum fun i hi ↦ ?_
  rw [hr i hi, Real.norm_eq_abs, sq_abs]
  exact le_of_eq (by ring)

end AreaAlgebra.Geometry
