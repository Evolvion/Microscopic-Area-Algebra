import AreaAlgebra.Pair
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
The fourth-order response of a finite product of calibrated readouts.
The first coefficient is in powers of the squared wave amplitude.
-/

open Filter Topology Finset
namespace AreaAlgebra.Readout

/-- A unit reference mean, a quadratic response a and quartic response b.
This records the actual one-sided limit, not a formal series identity. -/
def Expansion (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  Tendsto (fun t ↦ (f t-1-t^2*a)/t^4) (𝓝[>] 0) (𝓝 b)

private theorem amp : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

theorem Expansion.quadratic {f : ℝ → ℝ} {a b : ℝ} (h : Expansion f a b) :
    Tendsto (fun t ↦ (f t-1)/t^2) (𝓝[>] 0) (𝓝 a) := by
  unfold Expansion at h
  have he := ((amp.pow 2).mul h).add_const a
  simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add] at he
  refine he.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  change 0 < t at ht
  field_simp
  ring

theorem Expansion.mul {f g : ℝ → ℝ} {a b c d : ℝ} (hf : Expansion f a b)
    (hg : Expansion g c d) :
    Expansion (fun t ↦ f t * g t) (a+c) (b+d+a*c) := by
  have hl := hf.quadratic.mul hg.quadratic
  unfold Expansion at *
  apply ((hf.add hg).add hl).congr'
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  change 0 < t at ht
  field_simp
  ring

/-- All two-factor cross terms are accounted for. -/
theorem product {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ι → ℝ)
    (h : ∀ i ∈ s, Expansion (f i) (a i) (b i)) :
    Expansion (fun t ↦ ∏ i ∈ s, f i t) (∑ i ∈ s, a i)
      ((∑ i ∈ s, b i) + ((∑ i ∈ s, a i)^2 - ∑ i ∈ s, (a i)^2)/2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Expansion]
  | @insert j s hj ih =>
    have he := (h j (mem_insert_self _ _)).mul (ih fun i hi ↦ h i (mem_insert_of_mem hi))
    simp only [prod_insert hj, sum_insert hj]
    convert he using 1
    ring

/-- The area deficit in unnormalized units, after multiplying all factors
with the same reference scale w. H is the sum of the quartic corrections. -/
theorem deficitLimit {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (d h : ι → ℝ)
    {w : ℝ} (hw : 0 < w)
    (hexp : ∀ i ∈ s, Expansion (f i) (-d i/w) (-h i/w)) :
    Tendsto (fun t ↦ (w - w*(∏ i ∈ s, f i t) - t^2*(∑ i ∈ s, d i))/t^4)
      (𝓝[>] 0)
      (𝓝 ((∑ i ∈ s, h i) - ((∑ i ∈ s, d i)^2 - ∑ i ∈ s, (d i)^2)/(2*w))) := by
  have he := product s f (fun i ↦ -d i/w) (fun i ↦ -h i/w) hexp
  unfold Expansion at he
  simp_rw [div_pow, neg_sq, ← sum_div, sum_neg_distrib] at he
  have hl := he.const_mul (-w)
  rw [show -w * (-(∑ i ∈ s, h i)/w +
        ((-(∑ i ∈ s, d i)/w)^2 - (∑ i ∈ s, (d i)^2)/w^2)/2) =
      (∑ i ∈ s, h i) - ((∑ i ∈ s, d i)^2 - (∑ i ∈ s, (d i)^2))/(2*w) by
        field_simp
        ring] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  change 0 < t at ht
  field_simp
  ring

/-- A strict margin at fourth order implies the finite-amplitude branch
inequality for every sufficiently small nonzero wave. -/
theorem eventuallyPays {A cost : ℝ → ℝ} {s w H Q : ℝ}
    (area : Tendsto (fun t ↦ (w-A t-t^2*s)/t^4) (𝓝[>] 0) (𝓝 H))
    (entropy : Tendsto (fun t ↦ cost t/t^4) (𝓝[>] 0) (𝓝 Q))
    (margin : Q < H) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, t^2*s + cost t < w - A t := by
  have he := entropy.eventually_lt area margin
  filter_upwards [eventually_mem_nhdsWithin, he] with t ht he'
  change 0 < t at ht
  have hb := (div_lt_div_iff_of_pos_right (pow_pos ht 4)).mp he'
  linarith
/-- In a product of one-correction-per-layer pairs, a sufficiently
small total variance prevents the cross terms from using up the margin. -/
theorem individualMargin {w k V Q D E : ℝ} (hw : 0 < w) (hq : 0 < Q)
    (hvar : V < (k-1)*w) (hCS : D^2 ≤ 2*V*Q) (he : 0 ≤ E) :
    Q < k*Q - (D^2-E)/(2*w) := by
  rw [lt_sub_iff_add_lt, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
  nlinarith only [he, hCS, mul_lt_mul_of_pos_right hvar hq]

/-- At each layer this expansion follows from the actual four outcomes.
There is no statistical independence hypothesis inside this statement. -/
theorem pairFactor {w g p : ℝ} (d k : ℝ) (hw : 0 < w) (hg : 0 < g)
    (hp : 0 < p) (hp1 : p < 1) :
    Expansion (fun t ↦ Pair.mean (p-t^2*d/(2*g)) (Pair.area w k g p)/w)
      (-d/w) (-(k*(d^2/(4*(g^2*p*(1-p)))))/w) := by
  unfold Expansion
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [Pair.response w k g p d t hp hp1 hg]
  have := sub_pos.mpr hp1
  field_simp
  ring

/-- A finite family of actual Bernoulli pairs pays the full binary KL
cost at small amplitude. Each precondition concerns the input populations,
gaps or the available reference variance. -/
theorem familyPays {ι : Type*} (s : Finset ι) (d p g : ι → ℝ)
    {w k : ℝ} (hw : 0 < w) (hp : ∀ i ∈ s, 0 < p i)
    (hp1 : ∀ i ∈ s, p i < 1) (hg : ∀ i ∈ s, 0 < g i)
    (hs : 0 < ∑ i ∈ s, d i)
    (hv : 2*(∑ i ∈ s, (g i)^2*p i*(1-p i)) < (k-1)*w) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      t^2*(∑ i ∈ s, d i) +
        (∑ i ∈ s, 2 * Population.binary (p i-t^2*d i/(2*g i)) (p i)) <
      w - w*(∏ i ∈ s, Pair.mean (p i-t^2*d i/(2*g i)) (Pair.area w k (g i) (p i))/w) := by
  let v (i : ι) := (g i)^2*p i*(1-p i)
  let q (i : ι) := (d i)^2/(4*v i)
  have hvp (i : ι) (hi : i ∈ s) : 0 < v i :=
    mul_pos (mul_pos (pow_pos (hg i hi) 2) (hp i hi)) (sub_pos.mpr (hp1 i hi))
  have hqp (i : ι) (hi : i ∈ s) : 0 ≤ q i :=
    div_nonneg (sq_nonneg _) (by have := hvp i hi; positivity)
  have hCS : (∑ i ∈ s, d i)^2 ≤ 2*(2*∑ i ∈ s, v i)*(∑ i ∈ s, q i) := by
    have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (r := d) (f := fun i ↦ 4*v i) (g := q)
      (fun i hi ↦ by have := hvp i hi; positivity) hqp
      (fun i hi ↦ le_of_eq (by
        unfold q
        have := hvp i hi
        field_simp))
    rw [← mul_sum] at hc
    linarith only [hc]
  have hq : 0 < ∑ i ∈ s, q i := by
    by_contra! h
    have he := le_antisymm h (sum_nonneg hqp)
    rw [he, mul_zero] at hCS
    exact (not_lt.mpr hCS) (pow_pos hs 2)
  have limit := deficitLimit s
    (fun i t ↦ Pair.mean (p i-t^2*d i/(2*g i)) (Pair.area w k (g i) (p i))/w)
    d (fun i ↦ k*q i) hw (fun i hi ↦ pairFactor _ _ hw (hg i hi) (hp i hi) (hp1 i hi))
  rw [← mul_sum] at limit
  exact eventuallyPays (A := fun t ↦ w*(∏ i ∈ s,
      Pair.mean (p i-t^2*d i/(2*g i)) (Pair.area w k (g i) (p i))/w))
    (cost := fun t ↦ ∑ i ∈ s, 2 * Population.binary (p i-t^2*d i/(2*g i)) (p i))
    limit (Population.familyLimit s d p g hp hp1 hg)
    (individualMargin hw hq hv hCS (sum_nonneg fun _ _ ↦ sq_nonneg _))
/-- A bin of the grouped construction, after independence of copies.
The uncorrected deficit is d times the squared amplitude. -/
theorem groupFactor {w c d : ℝ} (y : ℝ → ℝ) (hw : 0 < w) (hc : 0 < c)
    (hy : Tendsto (fun t ↦ y t/t^2) (𝓝[>] 0) (𝓝 (-d/(2*Real.sqrt c)))) :
    Expansion (fun t ↦ 1+(-t^2*d-20*(y t)^2)/w) (-d/w) (-(5*d^2/c)/w) := by
  have he := ((hy.pow 2).const_mul (-20)).div_const w
  rw [show -20 * (-d/(2*Real.sqrt c))^2/w = -(5*d^2/c)/w by
    rw [div_pow, mul_pow, Real.sq_sqrt hc.le]
    ring] at he
  unfold Expansion
  refine he.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  change 0 < t at ht
  field_simp
  ring

/-- Sufficient margin for the grouped correction. A is the sum of squared
normalized increments and U is the sum of squared bin masses. -/
theorem groupMargin {w c M A D U : ℝ} (hw : 0 < w) (hc : 0 < c) (hu : 0 < U)
    (hscale : c*M ≤ w) (hCS : D^2 ≤ M*U) (hA : A ≤ 16*U) :
    A/(4*c) < 5*U/c - (D^2-U)/(2*w) := by
  have hl : c*D^2 ≤ w*U := (mul_le_mul_of_nonneg_left hCS hc.le).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hscale hu.le)
  field_simp
  nlinarith only [hl, mul_pos hc hu, mul_pos hw hu, mul_le_mul_of_nonneg_right hA hw.le]

/-- At each fixed mesh and wave, the grouped readout pays for the actual
preparation whenever the stated first moments and KL limit hold. -/
theorem groupsPay {ι : Type*} (s : Finset ι) (d : ι → ℝ) (y : ι → ℝ → ℝ)
    (cost : ℝ → ℝ) {w c A : ℝ} (hw : 0 < w) (hc : 0 < c)
    (hsize : c*s.card ≤ w) (hu : 0 < ∑ i ∈ s, (d i)^2)
    (hA : A ≤ 16 * ∑ i ∈ s, (d i)^2)
    (hy : ∀ i ∈ s, Tendsto (fun t ↦ y i t/t^2) (𝓝[>] 0)
      (𝓝 (-d i/(2*Real.sqrt c))))
    (hcost : Tendsto (fun t ↦ cost t/t^4) (𝓝[>] 0) (𝓝 (A/(4*c)))) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, t^2*(∑ i ∈ s, d i) + cost t <
      w - w*(∏ i ∈ s, (1+(-t^2*d i-20*(y i t)^2)/w)) := by
  have hCS : (∑ i ∈ s, d i)^2 ≤ (s.card : ℝ)*∑ i ∈ s, (d i)^2 := by
    simpa using sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (r := d) (f := fun _ ↦ (1:ℝ)) (g := fun i ↦ (d i)^2)
      (fun _ _ ↦ zero_le_one) (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ by simp)
  have he := deficitLimit s (fun i t ↦ 1+(-t^2*d i-20*(y i t)^2)/w) d
    (fun i ↦ 5*(d i)^2/c) hw (fun i hi ↦ groupFactor _ hw hc (hy i hi))
  rw [← sum_div, ← mul_sum] at he
  exact eventuallyPays (A := fun t ↦ w*(∏ i ∈ s, (1+(-t^2*d i-20*(y i t)^2)/w)))
    (cost := cost) he hcost (groupMargin hw hc hu hsize hCS hA)

end AreaAlgebra.Readout
