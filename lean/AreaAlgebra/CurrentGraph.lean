import AreaAlgebra.CurrentOperator
import AreaAlgebra.CurrentExcitation

/-!
# From second quantization to the common graph estimate

The same normalization √(2π) works for the zeroth, first and second
moments. The derivative input identifies the translation generator
with the positive energy form in occupation coordinates.
-/

open Filter MeasureTheory MeasureTheory.Measure Real Set Topology
open scoped FourierTransform SchwartzMap
namespace AreaAlgebra.CurrentGraph
open CurrentTests CurrentEnergy CurrentExcitation CurrentRemoval CurrentRestriction
open CurrentQuadrature CurrentOperator CurrentModes
noncomputable section

theorem mass_norm (f : Line) : ‖fourier (embed f)‖ = √(2*π) * moment 0 f := by
  rw [fourier_norm, CurrentModes.plancherel, Real.sqrt_mul (by positivity), mass]
  rfl

theorem first_norm (f : Line) : ‖realPacket (embed f)‖ ≤ √(2*π) * moment 1 f := by
  let g := fun t : ℝ ↦ |2*π*t|^1 * ‖𝓕 (test f) t‖^2
  have ig : Integrable g := by
    have h := ((𝓕 (test f)).memLp 2 volume).norm.integrable_mul
      ((𝓕 (test (d f))).memLp 2 volume).norm
    refine h.congr (Eventually.of_forall fun t ↦ ?_)
    change ‖𝓕 (test f) t‖ * ‖𝓕 (test (d f)) t‖ = _
    rw [momentum]
    unfold g
    ring
  have hn : |(-2:ℝ) * π| = 2 * π := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    norm_num
  have eq := Measure.integral_comp_div g (-2 * π)
  rw [hn, smul_eq_mul] at eq
  have ia := ig.comp_div (R := -2 * π) (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have nn : 0 ≤ᵐ[volume] (fun p ↦ g (p/(-2*π))) :=
    Eventually.of_forall (fun p ↦ by change 0 ≤ g _; unfold g; positivity)
  rw [packet_norm, moment, ← Real.sqrt_mul (by positivity), ← eq]
  apply Real.sqrt_le_sqrt
  refine le_trans ?_ (setIntegral_le_integral (s := Ioi (0:ℝ)) ia nn)
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with p hp
  have ht : (embed f).postcompCLM Complex.ofRealCLM = test f := by ext; rfl
  change p * ‖wave (embed f) p‖^2 = g (p / (-2*π))
  unfold wave g
  rw [ht, show 2*π*(p/(-2*π)) = -p by field_simp [Real.pi_ne_zero], abs_neg,
    abs_of_pos (mem_Ioi.mp hp), pow_one]

variable {ι : Type*} {b : Basis ι} {E : Submodule ℂ (CurrentFock.Space ι)}
  {Ω : E} (h : Invariant b.b E)
  (m : CurrentVacuum.Motion (compact h.J) Ω)

/-- Equality of the physical translation form and the sum of removed
particle energies. No estimate on fields is part of this condition. -/
def Translation {b : Basis ι} (h : Invariant b.b E)
    (m : CurrentVacuum.Motion (compact h.J) Ω) : Prop :=
  ∀ x, HasDerivAt (fun t ↦ (inner ℂ x (m.T t x)).im) (∑' r, ‖(h.energy x).w r‖^2) 0

def form (a : Translation h m) : Form m.T where
  M x := (h.energy x).M
  nonneg _ := Real.sqrt_nonneg _
  deriv x := by rw [Energy.squared]; exact a x

def graph (vac : Ω.1 = CurrentFock.embed ι (CurrentFock.state 0))
    (a : Translation h m) : Graph (compact h.J) Ω where
  M := (form h m a).M
  κ := √(2*π)
  nonneg := Real.sqrt_nonneg _
  ground := (form h m a).ground m.base
  field f v := by
    have le := bound (h.energy v) (embed f)
    rw [mass_norm] at le
    exact le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (first_norm f)
      (norm_nonneg _)))
  excited f := by
    have eq := excited m (form h m a) (coordinates h) vac f
    rw [CurrentEnergy.energy]
    refine (sq_le_sq₀ ((form h m a).nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (q_nonneg _))).mp ?_
    rw [eq, mul_pow, Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos]) (sq_nonneg _)

end
end AreaAlgebra.CurrentGraph
