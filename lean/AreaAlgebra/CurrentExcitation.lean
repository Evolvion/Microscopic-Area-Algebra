import AreaAlgebra.CurrentRealField
import AreaAlgebra.CurrentRestriction

/-!
# Energy of the vacuum excitation

The imaginary part of the one-particle matrix coefficient is fixed by
the current commutator. Its derivative along translations is exactly
π times the squared L² norm of the differentiated test. The cut is
contractive for this form by orthogonal additivity of the derivative.
-/

open Filter MeasureTheory Real Set Topology
open scoped SchwartzMap ComplexConjugate
namespace AreaAlgebra.CurrentExcitation
open CurrentTests CurrentPacket CurrentRestriction
noncomputable section

theorem imaginary (f g : Line) :
    (inner ℂ (current f) (current g)).im = -π * ∫ x, d f x * g x := by
  have v := congrArg Complex.im (centralTerm g f)
  rw [← inner_conj_symm (current g) (current f)] at v
  simp only [Complex.sub_im, Complex.conj_im, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    show (2:ℂ).re = 2 by norm_num, show (2:ℂ).im = 0 by norm_num] at v
  simp_rw [mul_comm (d f _)]
  linarith

theorem derivative (f : Line) :
    HasDerivAt (fun t ↦ (inner ℂ (current f) (current (translate t f))).im)
      (π * q (d f)^2) 0 := by
  let F : ℝ → ℝ → ℝ := fun t x ↦ d f x * f (x-t)
  let D : ℝ → ℝ → ℝ := fun t x ↦ d f x * (-d f (x-t))
  obtain ⟨B,hB⟩ := (d f).hasCompactSupport.exists_bound_of_continuous (d f).continuous
  have hd : ∀ x t : ℝ, HasDerivAt (fun s ↦ F s x) (D t x) t := by
    intro x t
    have e := (hasDeriv f (x-t)).comp t ((hasDerivAt_id' t).const_sub x)
    simpa [F,D, Function.comp_def] using e.const_mul (d f x)
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (x₀ := (0:ℝ)) (μ := volume) (s := univ)
    (bound := fun x ↦ ‖d f x‖ * B)
    univ_mem (Eventually.of_forall fun t ↦
      ((d f).continuous.mul (f.continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable)
    (CurrentTests.integrable (d f * translate 0 f))
    (by unfold D; fun_prop)
    (Eventually.of_forall fun x t _ ↦ by
      unfold D
      rw [norm_mul, norm_neg]
      exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))
    ((CurrentTests.integrable (d f)).norm.mul_const B)
    (Eventually.of_forall fun x t _ ↦ hd x t)
  have h0 : (∫ x, D 0 x) = -q (d f)^2 := by
    rw [q_sq]
    simp only [D, sub_zero, mul_neg, integral_neg, pow_two]
  simp_rw [imaginary]
  have z := he.2.const_mul (-π)
  rw [h0, neg_mul_neg] at z
  exact z

variable {B K : Type*}
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {E : Submodule ℂ B} {j : K →ₗᵢ[ℂ] B}
  {T : ℝ → E →ₗᵢ[ℂ] E} {J : 𝓢(ℝ,ℝ) →ₗ[ℝ] Module.End ℂ E} {Ω : E}

/-- Positive translation energy on the common domain, expressed
without any choice of representation for the unbounded generator. -/
structure Form (T : ℝ → E →ₗᵢ[ℂ] E) where
  M : E → ℝ
  nonneg : ∀ x, 0 ≤ M x
  deriv : ∀ x, HasDerivAt (fun t ↦ (inner ℂ x (T t x)).im) (M x ^ 2) 0

omit [CompleteSpace B] in
theorem Form.ground (e : Form T) (fixed : ∀ t, T t Ω = Ω) : e.M Ω = 0 := by
  have hd := e.deriv Ω
  simp_rw [fixed] at hd
  exact sq_eq_zero_iff.mp (hd.unique (hasDerivAt_const _ _))

theorem Form.contract (e : Form T) (h : Stable j E)
    (comm : ∀ t x, h.cut (T t x) = T t (h.cut x)) (x : E) :
    e.M (h.cut x) ≤ e.M x := by
  have sym (x y : E) : inner ℂ (h.cut x) y = inner ℂ x (h.cut y) :=
    CurrentLemma.symmetric j x.1 y.1
  have idem (x : E) : h.cut (h.cut x) = h.cut x := h.fixed (h.project x)
  have sum (t : ℝ) : (inner ℂ (h.cut x) (T t (h.cut x))).im +
      (inner ℂ (x - h.cut x) (T t (x - h.cut x))).im = (inner ℂ x (T t x)).im := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, sym, ← comm, idem,
      sym, comm]
    simp only [Complex.sub_im]
    ring
  have hd := (e.deriv (h.cut x)).add (e.deriv (x - h.cut x))
  change HasDerivAt (fun t ↦ (inner ℂ (h.cut x) (T t (h.cut x))).im +
    (inner ℂ (x - h.cut x) (T t (x - h.cut x))).im) _ _ at hd
  simp_rw [sum] at hd
  have eq := hd.unique (e.deriv x)
  exact (sq_le_sq₀ (e.nonneg _) (e.nonneg _)).mp (by linarith [sq_nonneg (e.M (x - h.cut x))])

variable {ι : Type*} {D : Submodule ℂ (CurrentFock.Space ι)}
  {F : 𝓢(ℝ,ℝ) →ₗ[ℝ] Module.End ℂ D} {v : D} {b : CurrentQuadrature.Basis ι}

theorem excited (m : CurrentVacuum.Motion (compact F) v) (e : Form m.T)
    (coords : CurrentRealField.Coordinates b F)
    (vac : v.1 = CurrentFock.embed ι (CurrentFock.state 0)) (f : Line) :
    e.M (compact F f v)^2 = π * q (d f)^2 := by
  have h (g : Line) : (compact F g v).1 = CurrentParticle.one b.b (current g) :=
    coords.vacuum vac (CurrentModes.embed g)
  have eq (t : ℝ) : inner ℂ (compact F f v) (m.T t (compact F f v)) =
      inner ℂ (current f) (current (translate t f)) := by
    rw [m.shift, m.base]
    change inner ℂ (compact F f v).1 (compact F (translate t f) v).1 = _
    rw [h,h, (CurrentParticle.one b.b).inner_map_map]
  have hd := e.deriv (compact F f v)
  simp_rw [eq] at hd
  exact hd.unique (derivative f)

end
end AreaAlgebra.CurrentExcitation
