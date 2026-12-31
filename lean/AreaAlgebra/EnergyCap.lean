import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded measurements of a local energy form

The polynomial approximation, curvature variances, Gaussian expectation
formula and the construction of the associated local operators are analytic
inputs. Here we verify the response of the cosine measurement, its size,
the range exponent and the extrapolation used in the converse.
-/

open Filter Topology Real

namespace AreaAlgebra.EnergyCap

/-- Stability of the quadratic target from its polarized form. The input
b is the cross term and c the quadratic error for an approximation. -/
theorem stability (b c z : ℝ) (hb : |b| ≤ 4/3*z) (hc : |c| ≤ 4/3*z^2) :
    |2*b+c| ≤ 4/3*z*(2+z) := by
  rw [abs_le] at hb hc ⊢
  constructor <;> linarith

/-- Realizing a square by a bounded detector. This is the actual Gaussian
expectation after vacuum subtraction, not a truncated Taylor polynomial. -/
theorem response (m σ : ℝ) (hs : 0 < σ) :
    Tendsto (fun t : ℝ ↦ 2*σ^2*(1-cos (t*m/σ))/t^2) (𝓝[≠] 0) (𝓝 (m^2)) := by
  by_cases hm : m = 0
  · subst m
    simp
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun t : ℝ ↦ t*m/(2*σ)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (ht.mul_const m).div_const (2*σ)
  have h := ((continuous_sinc.continuousAt.tendsto.comp hu).pow 2).const_mul (m^2)
  rw [sinc_zero, one_pow, mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht0
  have ht' : t ≠ 0 := ht0
  have hx : t*m/(2*σ) ≠ 0 := div_ne_zero (mul_ne_zero ht' hm) (by positivity)
  have he : 1 - cos (t*m/σ) = 2*sin (t*m/(2*σ))^2 := by
    have hc := cos_two_mul' (t*m/(2*σ))
    rw [show 2*(t*m/(2*σ)) = t*m/σ by ring] at hc
    linarith only [hc,sin_sq_add_cos_sq (t*m/(2*σ))]
  change m^2*sinc (t*m/(2*σ))^2 = _
  rw [sinc_of_ne_zero hx, he]
  field_simp

/-- Pointwise envelope for the spectral calculus used in the paper. -/
theorem envelope (x σ : ℝ) :
    |2*√(exp 1)*σ^2*(exp (-(1/2))-cos x)| ≤ 2*(1+√(exp 1))*σ^2 := by
  have he : √(exp 1)*exp (-(1/2)) = 1 := by
    have hr : √(exp 1) = exp (1/2) := by
      rw [← Real.sqrt_sq (Real.exp_pos (1/2)).le, sq, ← exp_add,
          show (1:ℝ)/2+1/2 = 1 by norm_num]
    rw [hr, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*√(exp 1)*σ^2)]
  have hb : |exp (-(1/2))-cos x| ≤ exp (-(1/2))+1 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (exp_pos _)]
    exact add_le_add_right (abs_cos_le_one x) _
  apply (mul_le_mul_of_nonneg_left hb (by positivity :
    0 ≤ 2*√(exp 1)*σ^2)).trans
  linarith only [congrArg (fun u : ℝ ↦ u*σ^2) he]

/-- The detector envelope applied to a weighted variance trace.
The summands may be operators and need not commute. -/
theorem rangePower {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι) (x : ι → E) (w : ι → ℝ)
    (n C D : ℝ) (hd : 0 ≤ D)
    (hc : ∑ i ∈ s, w i ≤ C*n^4) (hx : ∀ i ∈ s, ‖x i‖ ≤ D*w i) :
    ‖∑ i ∈ s, x i‖ ≤ C*D*n^4 := by
  apply (norm_sum_le s x).trans
  refine (Finset.sum_le_sum hx).trans ?_
  rw [← Finset.mul_sum]
  have hi := mul_le_mul_of_nonneg_left hc hd
  linarith only [hi]

/-- The preparations outside the budget need not exist. Three admissible
settings bound the extrapolated quadratic error Q in a new direction. -/
theorem extrapolate (M t c Q qp qm q0 η K : ℝ)
    (hm : 0 < M) (hc : 0 < c) (hs : t^2*M=c^2)
    (hp : |qp| ≤ K*η) (hn : |qm| ≤ K*η) (hz : |q0| ≤ K*η)
    (he : 2*t^2*Q=qp+qm-2*q0) :
    |Q| ≤ 2*K*η*M/c^2 := by
  have h : 2*t^2*|Q| ≤ 4*K*η := by
    rw [← abs_of_nonneg (show 0 ≤ 2*t^2 by positivity), ← abs_mul, he]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [abs_add_le qp qm,hp,hn,hz]
  have h1 := mul_le_mul_of_nonneg_right h hm.le
  rw [le_div_iff₀ (by positivity), ← hs]
  linarith only [h1]

/-- Inverting the k log k law. Put W = log(1/η). -/
theorem inverseRate {ι : Type*} {l : Filter ι} (W k : ι → ℝ)
    (a : ℝ) (ha : 0 < a) (hw : Tendsto W l atTop)
    (hk : Tendsto (fun i ↦ k i / (W i / log (W i))) l (𝓝 a)) :
    Tendsto (fun i ↦ k i * log (k i) / W i) l (𝓝 a) := by
  have hl := Real.tendsto_log_atTop.comp hw
  have hll : Tendsto (fun i ↦ log (log (W i)) / log (W i)) l (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl
  have h := hk.mul ((((hk.log ha.ne').div_atTop hl).add_const 1).sub hll)
  rw [zero_add, sub_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [hw.eventually_gt_atTop 1, hk.eventually_const_lt ha] with i hi hp
  have hwi : W i ≠ 0 := by linarith
  have hli := (log_pos hi).ne'
  have hki : k i ≠ 0 := by
    intro hz
    rw [hz,zero_div] at hp
    exact lt_irrefl _ hp
  change k i / (W i / log (W i)) *
    (log (k i/(W i/log (W i))) / log (W i) + 1 - log (log (W i))/log (W i)) = _
  rw [Real.log_div hki (div_ne_zero hwi hli), Real.log_div hwi hli]
  field_simp
  ring

/-- An energy growing with coefficient 2R can be used to extrapolate
when the carrier slope a is strictly below 1/(2R). -/
theorem outsideError {ι : Type*} {l : Filter ι} (W k M : ι → ℝ)
    (R a : ℝ) (ha : 0 < a) (hsmall : 2*R*a < 1)
    (hw : Tendsto W l atTop) (hk : Tendsto k l atTop)
    (hscale : Tendsto (fun i ↦ k i / (W i / log (W i))) l (𝓝 a))
    (hm : ∀ᶠ i in l, 0 < M i)
    (hcost : Tendsto (fun i ↦ log (M i)/(k i*log (k i))) l (𝓝 (2*R))) :
    Tendsto (fun i ↦ exp (-W i)*M i) l (𝓝 0) := by
  have h : Tendsto (fun i ↦ log (M i)/W i) l (𝓝 (2*R*a)) := by
    refine (hcost.mul (inverseRate W k a ha hw hscale)).congr' ?_
    filter_upwards [hk.eventually_gt_atTop 1] with i hi
    have hk0 : k i ≠ 0 := by linarith
    have hl := (Real.log_pos hi).ne'
    rw [← mul_div_assoc, div_mul_cancel₀ _ (mul_ne_zero hk0 hl)]
  have hs := (tendsto_const_nhds (x := (1:ℝ))).sub h
  have ht := hs.pos_mul_atTop (sub_pos.mpr hsmall) hw
  refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)).congr' ?_
  filter_upwards [hm, hw.eventually_gt_atTop 0] with i hi hw0
  change exp (-((1-log (M i)/W i)*W i)) = _
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hw0.ne', neg_sub,
      sub_eq_add_neg, add_comm, Real.exp_add, Real.exp_log hi]

/-- Transfer the nonzero sample response to a lower bound on the
range per resolution unit. The bound u controls k times the local
one-particle ratio, so only an upper envelope on that ratio is required. -/
theorem rangeFloor {ι : Type*} {l : Filter ι} (R a : ℝ) (hr : 0 < R)
    (k L A q u d err : ι → ℝ)
    (hscale : Tendsto (fun i ↦ k i/L i) l (𝓝 a))
    (hu : Tendsto u l (𝓝 (1/(π*R)))) (hd : Tendsto d l (𝓝 (7/320)))
    (he : Tendsto err l (𝓝 0)) (hrange : ∀ᶠ i in l,
      0 < k i ∧ 0 < L i ∧ 0 ≤ A i ∧ k i*q i ≤ u i ∧ d i ≤ err i + A i*q i) :
    ∀ x < (7/320)*(π*R)*a, ∀ᶠ i in l, x < A i/L i := by
  have hp : (0:ℝ) < 1/(π*R) := by positivity
  have ht := (((hd.sub he).mul hscale).div hu hp.ne')
  rw [sub_zero, show (7/320:ℝ)*a/(1/(π*R)) = (7/320)*(π*R)*a by field_simp] at ht
  intro x hx
  filter_upwards [ht.eventually_const_lt hx, hrange, hu.eventually_const_lt hp] with i hi h hu0
  obtain ⟨hk,hl,hA,hq,hs⟩ := h
  apply hi.trans_le
  change (d i - err i)*(k i/L i)/u i ≤ A i/L i
  have h1 := mul_le_mul_of_nonneg_right hs hk.le
  have h2 := mul_le_mul_of_nonneg_left hq hA
  field_simp
  linarith only [h1,h2]

/-- Exact limiting coefficient obtained by letting the carrier slope
increase to the reciprocal of twice the parent radius. -/
theorem coefficient (R C : ℝ) (hr : 0 < R)
    (h : ∀ a : ℝ, 0 < a → a < 1 → (7/320)*(π*R)*(a/(2*R)) ≤ C) :
    7*π/640 ≤ C := by
  have hf : Tendsto (fun a : ℝ ↦ (7/320)*(π*R)*(a/(2*R))) (𝓝[<] 1) (𝓝 (7*π/640)) := by
    rw [show 7*π/640 = (7/320)*(π*R)*(1/(2*R)) by field_simp; ring]
    exact ((continuous_const.mul (continuous_id.div_const (2*R))).continuousWithinAt).tendsto
  refine le_of_tendsto hf ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds
    (by norm_num : (0:ℝ) < 1))] with a ha hb
  exact h a hb ha

end AreaAlgebra.EnergyCap
