import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Binary reservoir costs. The amplitude tends to zero from above and the
probability shift is proportional to its square. The proof uses the
logarithmic Taylor series with a quantitative bound on the remainder.
-/

open Filter Topology Finset
namespace AreaAlgebra.Population

/-- Relative entropy of a Bernoulli preparation against the reference
population p. All applications below keep both populations in (0,1). -/
noncomputable def binary (q p : ℝ) : ℝ :=
  q * Real.log (q/p) + (1-q) * Real.log ((1-q)/(1-p))

private theorem strictTerm {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hne : q ≠ p) : q - p < q * Real.log (q/p) := by
  have h := Real.log_lt_sub_one_of_pos (div_pos hp hq)
    (mt (div_eq_one_iff_eq hq.ne').mp (Ne.symm hne))
  rw [Real.log_div hp.ne' hq.ne'] at h
  have hh := mul_lt_mul_of_pos_left h hq
  rw [mul_sub q (p/q), mul_div_cancel₀ _ hq.ne'] at hh
  rw [Real.log_div hq.ne' hp.ne']
  linarith

theorem strictPositive {p q : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hq1 : q < 1) (hne : q ≠ p) : 0 < binary q p := by
  unfold binary
  have ha := strictTerm hp hq hne
  have hb := strictTerm (sub_pos.mpr hp1) (sub_pos.mpr hq1)
    (show 1-q ≠ 1-p by exact fun h ↦ hne (by linarith))
  linarith

/-- On a time-even wave the uncorrected readout accounts only for the
radiative part. A shifted register forces a strictly negative branch gap. -/
theorem oneBitFails {p q : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hq1 : q < 1) (hne : q ≠ p) (radiative : ℝ) :
    radiative - (radiative + binary q p) < 0 := by
  linarith only [strictPositive hp hp1 hq hq1 hne]

private noncomputable def remainder (a t : ℝ) : ℝ :=
  (t^2*a + (t^2*a)^2/2 + Real.log (1-t^2*a))/t^4

private theorem amp : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

private theorem small (a : ℝ) : Tendsto (remainder a) (𝓝[>] 0) (𝓝 0) := by
  have ha : Tendsto (fun t : ℝ ↦ |t^2*a|) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((amp.pow 2).mul_const a).abs)
  have bound : Tendsto (fun t : ℝ ↦ t^2*|a|^3 / (1-|t^2*a|)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Pi.div_def] using (((amp.pow 2).mul_const (|a|^3)).div (ha.const_sub 1) (by norm_num))
  apply squeeze_zero_norm' _ bound
  filter_upwards [eventually_mem_nhdsWithin, ha.eventually_lt_const zero_lt_one] with t ht he
  change 0 < t at ht
  have hs := Real.abs_log_sub_add_sum_range_le he 2
  norm_num [Finset.sum_range_succ] at hs
  rw [Real.norm_eq_abs, remainder, abs_div, abs_of_pos (pow_pos ht 4)]
  apply (div_le_div_of_nonneg_right hs (pow_pos ht 4).le).trans
  rw [abs_mul, abs_of_pos (pow_pos ht 2)]
  have he' : 0 < 1 - t^2*|a| := sub_pos.mpr (by
    rwa [abs_mul, abs_of_pos (pow_pos ht 2)] at he)
  exact le_of_eq (by field_simp)
private theorem cell (d : ℝ) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ ↦ ((p+t^2*d)*Real.log ((p+t^2*d)/p)-t^2*d)/t^4)
      (𝓝[>] 0) (𝓝 (d^2/(2*p))) := by
  have h : Tendsto (fun t : ℝ ↦ p+t^2*d) (𝓝[>] 0) (𝓝 p) := by
    simpa using (((amp.pow 2).mul_const d).const_add p)
  have he := ((h.mul (small (-d/p))).add_const (d^2/(2*p))).sub
    (((amp.pow 2).mul_const (d^3)).div_const (2*p^2))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, mul_zero, zero_add, zero_div, sub_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  change 0 < t at ht
  dsimp only [remainder]
  rw [show (p+t^2*d)/p = 1-t^2*(-d/p) by field_simp; ring]
  field_simp
  ring

/-- The factor 1/2 is for one Bernoulli register, without an
assumption about the sign of the desired shift. -/
theorem binaryLimit (d : ℝ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    Tendsto (fun t : ℝ ↦ binary (p+t^2*d) p/t^4) (𝓝[>] 0)
      (𝓝 (d^2/(2*p*(1-p)))) := by
  have h := (cell d hp).add (cell (-d) (sub_pos.mpr hp1))
  rw [show d^2/(2*p)+(-d)^2/(2*(1-p)) = d^2/(2*p*(1-p)) by
    have := sub_pos.mpr hp1
    field_simp
    ring] at h
  refine h.congr (fun t ↦ ?_)
  dsimp only [binary]
  rw [show 1-(p+t^2*d) = 1-p+t^2*(-d) by ring]
  ring

/-- Splitting a compensating shift equally over two identical thermal
bits gives the coefficient d²/(4v), with v the variance per bit. -/
theorem pairLimit (d : ℝ) {p g : ℝ} (hp : 0 < p) (hp1 : p < 1) (hg : 0 < g) :
    Tendsto (fun t : ℝ ↦ 2*binary (p-t^2*d/(2*g)) p/t^4) (𝓝[>] 0)
      (𝓝 (d^2/(4*(g^2*p*(1-p))))) := by
  have h := (binaryLimit (-d/(2*g)) hp hp1).const_mul 2
  rw [show 2*((-d/(2*g))^2/(2*p*(1-p))) = d^2/(4*(g^2*p*(1-p))) by
    have := sub_pos.mpr hp1
    field_simp
    ring] at h
  refine h.congr (fun t ↦ ?_)
  rw [show p-t^2*d/(2*g) = p+t^2*(-d/(2*g)) by ring, mul_div_assoc]


/-- The entropy lost to a finite family of paired compensating bits,
with no restriction on the signs or relative sizes of the shifts. -/
theorem familyLimit {ι : Type*} (s : Finset ι) (d p g : ι → ℝ)
    (hp : ∀ i ∈ s, 0 < p i) (hp1 : ∀ i ∈ s, p i < 1)
    (hg : ∀ i ∈ s, 0 < g i) :
    Tendsto (fun t : ℝ ↦
      (∑ i ∈ s, 2 * binary (p i-t^2*d i/(2*g i)) (p i))/t^4)
      (𝓝[>] 0) (𝓝 (∑ i ∈ s, (d i)^2/(4*((g i)^2*p i*(1-p i))))) := by
  simp_rw [sum_div]
  exact tendsto_finsetSum s (fun i hi ↦ pairLimit (d i) (hp i hi) (hp1 i hi) (hg i hi))

/-- The undoubled version used in the simultaneous preparation theorem. -/
theorem singleLimit (d : ℝ) {p g : ℝ} (hp : 0 < p) (hp1 : p < 1) (hg : 0 < g) :
    Tendsto (fun t : ℝ ↦ binary (p-t^2*d/g) p/t^4) (𝓝[>] 0)
      (𝓝 (d^2/(2*(g^2*p*(1-p))))) := by
  have h := binaryLimit (-d/g) hp hp1
  rw [show (-d/g)^2/(2*p*(1-p)) = d^2/(2*(g^2*p*(1-p))) by
    have := sub_pos.mpr hp1
    field_simp] at h
  refine h.congr (fun t ↦ ?_)
  rw [show p-t^2*d/g = p+t^2*(-d/g) by ring]

end AreaAlgebra.Population
