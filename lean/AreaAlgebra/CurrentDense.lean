import AreaAlgebra.CurrentOperator

/-!
# An unconditional dense domain for the real smeared current

The energy form is realized on every finite linear combination of
occupation basis vectors. This construction needs only a packet basis,
whose existence is proved separately. No net, projection, translation
implementation or hypothesis about the energy generator occurs here.
-/

open Filter MeasureTheory Real Set Topology
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
namespace AreaAlgebra.CurrentDense
open CurrentFock CurrentMomentum CurrentRemoval CurrentQuadrature CurrentOperator
noncomputable section

variable {ι : Type*} {b : HilbertBasis ι ℂ Particle} {x y : Space ι}

theorem row_zero (b : HilbertBasis ι ℂ Particle) (m : Occ ι) : row b 0 m = 0 := by
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [row_coord, lp.coeFn_zero, map_zero, map_zero, lp.coeFn_zero]
  rfl

theorem row_add (b : HilbertBasis ι ℂ Particle) (x y : Space ι) (m : Occ ι) :
    row b (x+y) m = row b x m + row b y m := by
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [row_coord, lp.coeFn_add, map_add, map_add, lp.coeFn_add, Pi.add_apply, Pi.add_apply, row_coord, row_coord]

theorem row_smul (b : HilbertBasis ι ℂ Particle) (c : ℂ) (x : Space ι) (m : Occ ι) :
    row b (c • x) m = c • row b x m := by
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [row_coord, lp.coeFn_smul, map_smul, map_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, row_coord]

def zero (b : HilbertBasis ι ℂ Particle) : Energy b 0 where
  w _ := 0
  weight m := by
    rw [row_zero, map_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with p hp
    rw [hp, Pi.zero_apply, mul_zero]
  finite := by simp

def add (e : Energy b x) (g : Energy b y) : Energy b (x + y) where
  w m := e.w m + g.w m
  weight m := by
    rw [row_add, map_add]
    filter_upwards [Lp.coeFn_add (e.w m) (g.w m),
      Lp.coeFn_add (includeWave (row b x m)) (includeWave (row b y m)),e.weight m,g.weight m]
      with p ha hb he hg
    rw [ha,hb,Pi.add_apply,Pi.add_apply,he,hg,mul_add]
  finite := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) ?_
      ((e.finite.add g.finite).mul_left 2)
    intro m
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (e.w m) (g.w m)) 2,
      sq_nonneg (‖e.w m‖ - ‖g.w m‖)]

def scale (c : ℂ) (e : Energy b x) : Energy b (c • x) where
  w m := c • e.w m
  weight m := by
    rw [row_smul, map_smul]
    filter_upwards [Lp.coeFn_smul c (e.w m), Lp.coeFn_smul c (includeWave (row b x m)),
      e.weight m] with p ha hb he
    rw [ha,hb,Pi.smul_apply,Pi.smul_apply,he,smul_eq_mul,smul_eq_mul,mul_left_comm]
  finite := by
    simp only [norm_smul, mul_pow]
    exact e.finite.mul_left _

def domain (b : HilbertBasis ι ℂ Particle) : Submodule ℂ (Space ι) where
  carrier := {x | Nonempty (Energy b x)}
  zero_mem' := ⟨zero b⟩
  add_mem' := by
    rintro x y ⟨h⟩ ⟨g⟩
    exact ⟨add h g⟩
  smul_mem' := by
    rintro c x ⟨h⟩
    exact ⟨scale c h⟩

def J (b : HilbertBasis ι ℂ Particle) : 𝓢(ℝ,ℝ) →ₗ[ℝ] domain b →ₗ[ℂ] Space ι :=
  field (fun x ↦ Classical.choice x.property)

theorem action (e : Energy b x) (f : 𝓢(ℝ,ℝ)) :
    J b f ⟨x, ⟨e⟩⟩ = applyField e f := rfl

/-- The field on any invariant domain in the projection argument is
the restriction of this same operator. -/
theorem restrict {E : Submodule ℂ (Space ι)} (h : Invariant b E) (x : E) (f : 𝓢(ℝ,ℝ)) :
    (h.J f x).1 = J b f ⟨x.1, ⟨h.energy x⟩⟩ := rfl

def weight (v : Particle) (p : ℝ) : ℂ := (√p : ℂ) * includeWave v p

theorem basis_weight (d : Basis ι) (i : ι) : MemLp (weight (d.b i)) 2 := by
  let f := fun p : ℝ ↦ (√p : ℂ) * ((√p : ℂ) * profile (d.g i) p)
  have hc : Continuous (profile (d.g i)) :=
    (𝓕 (d.g i)).continuous.comp (continuous_id.div_const (-2 * π))
  have hf : Continuous f := by unfold f; fun_prop
  have hs : HasCompactSupport f := (d.compact i).mul_left.mul_left
  apply (hf.memLp_of_hasCompactSupport hs).ae_eq
  filter_upwards [d.wave i] with p h
  rw [weight,h]

theorem row_absent (b : HilbertBasis ι ℂ Particle) (n m : Occ ι) (h : ∀ i, m + unit i ≠ n) :
    row b (embed ι (state n)) m = 0 := by
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [row_coord, map_zero, lp.coeFn_zero, Pi.zero_apply]
  change down i (ket n) m = _
  rw [down_apply]
  simp [ket, h]

theorem row_present (b : HilbertBasis ι ℂ Particle) (m : Occ ι) (i : ι) :
    row b (embed ι (state (m + unit i))) m = (√(m i + 1) : ℂ) • b i := by
  apply b.repr.injective
  apply lp.ext
  funext l
  rw [row_coord, map_smul, b.repr_self, lp.coeFn_smul, lp.coeFn_single, Pi.smul_apply]
  change down l (ket (m + unit i)) m = _
  rw [down_apply]
  by_cases e : l = i
  · simp [e,ket]
  · have ne : m + unit l ≠ m + unit i := fun h ↦
      e (Finsupp.single_left_injective (one_ne_zero : (1:ℕ) ≠ 0) (add_left_cancel h))
    simp [ket,ne,Pi.single_eq_of_ne e]

theorem weight_zero : weight 0 =ᵐ[volume] (0 : ℝ → ℂ) := by
  unfold weight
  rw [map_zero]
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with p hp
  rw [hp, Pi.zero_apply, mul_zero]

theorem weight_state (d : Basis ι) (n m : Occ ι) :
    MemLp (weight (row d.b (embed ι (state n)) m)) 2 := by
  by_cases h : ∃ i, m + unit i = n
  · obtain ⟨i,rfl⟩ := h
    rw [row_present]
    apply ((basis_weight d i).const_smul (√(m i + 1) : ℂ)).ae_eq
    unfold weight
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (√(m i + 1) : ℂ) (includeWave (d.b i))] with p hp
    rw [hp, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
  · rw [row_absent _ _ _ (not_exists.mp h)]
    exact (MemLp.zero).ae_eq weight_zero.symm

def occupation (d : Basis ι) (n : Occ ι) : Energy d.b (embed ι (state n)) where
  w m := (weight_state d n m).toLp _
  weight m := (weight_state d n m).coeFn_toLp
  finite := by
    apply summable_of_ne_finset_zero (s := n.support.image (fun i ↦ n - unit i))
    intro m hm
    have ne (i : ι) : m + unit i ≠ n := by
      rintro rfl
      exact hm (Finset.mem_image.mpr ⟨i,Finsupp.mem_support_iff.mpr (by rw [increment]; omega),
        add_tsub_cancel_right _ _⟩)
    have h : (weight_state d n m).toLp _ = 0 := by
      apply Lp.eq_zero_iff_ae_eq_zero.mpr
      have hw := (weight_state d n m).coeFn_toLp
      refine hw.trans ?_
      rw [row_absent _ _ _ ne]
      exact weight_zero
    simp [h]

theorem dense (d : Basis ι) : Dense (↑(domain d.b) : Set (Space ι)) := by
  intro x
  apply mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top x)
  apply Eventually.of_forall
  intro s
  apply (domain d.b).sum_mem
  intro m _
  have h := (domain d.b).smul_mem (x m)
    (show embed ι (state m) ∈ domain d.b from ⟨occupation d m⟩)
  rw [basis, ← lp.single_smul, smul_eq_mul, mul_one] at h
  exact h

end
end AreaAlgebra.CurrentDense
