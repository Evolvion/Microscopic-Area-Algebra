import AreaAlgebra.CurrentPacket
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# A Hilbert basis made of physical positive-frequency tests

Start with a smooth bump in a positive momentum band. All affine
translates of such packets are again of the same kind. Irreducibility
gives density, then countable Gram–Schmidt supplies an orthonormal
basis. Inverse Fourier transformation gives the Schwartz smearing for
each basis vector with the normalization of the real-line current.
-/

open Filter MeasureTheory MeasureTheory.Measure Real Set Topology InnerProductSpace
open scoped FourierTransform ContDiff SchwartzMap
namespace AreaAlgebra.CurrentBasis
open CurrentMomentum
noncomputable section

def packets : Submodule ℂ Particle where
  carrier := {u | ∃ h : ℝ → ℂ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧
    tsupport h ⊆ Ioi 0 ∧ ∀ᵐ p : ℝ, includeWave u p = (√p : ℂ) * h p}
  zero_mem' := by
    refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_, ?_⟩
    · simp
    · rw [map_zero]
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with p hp
      simp
  add_mem' := by
    rintro u v ⟨f,hf,cf,sf,ef⟩ ⟨g,hg,cg,sg,eg⟩
    refine ⟨f+g,hf.add hg,cf.add cg,(tsupport_add f g).trans (union_subset sf sg),?_⟩
    rw [map_add]
    filter_upwards [ef,eg,Lp.coeFn_add (includeWave u) (includeWave v)] with p h k a
    rw [a,Pi.add_apply,Pi.add_apply,h,k,mul_add]
  smul_mem' := by
    rintro c u ⟨f,hf,cf,sf,ef⟩
    refine ⟨fun p ↦ c * f p,contDiff_const.mul hf,
      HasCompactSupport.mul_left (f := fun _ ↦ c) cf,
      tsupport_mul_subset_right.trans sf,?_⟩
    rw [map_smul]
    filter_upwards [ef,Lp.coeFn_smul c (includeWave u)] with p h a
    rw [a,Pi.smul_apply,smul_eq_mul,h]
    ring

theorem stable (s : Change) {x : Particle} (hx : x ∈ packets) : action s x ∈ packets := by
  obtain ⟨h,hh,ch,sh,eh⟩ := hx
  let c := fun p : ℝ ↦ Complex.exp (↑(s.t*p) * Complex.I) * (s.a : ℂ)
  have hc : ContDiff ℝ ∞ c :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
      contDiff_const).cexp.mul contDiff_const
  let u := Homeomorph.mulLeft₀ s.a s.pos.ne'
  have hu : ContDiff ℝ ∞ u := contDiff_const.mul contDiff_id
  refine ⟨fun p ↦ c p * h (s.a*p), hc.mul (hh.comp hu),
    HasCompactSupport.mul_left (f := c) (ch.comp_homeomorph u), ?_, ?_⟩
  · intro p hp
    have e : s.a * p ∈ tsupport h :=
      tsupport_comp_subset_preimage h u.continuous (tsupport_mul_subset_right hp)
    exact (mul_pos_iff_of_pos_left s.pos).mp (sh e)
  · filter_upwards [s.formula x, s.rescale.ae eh] with p ha hb
    change (s.act x).1 p = _
    change x.1 (s.a*p) = _ at hb
    rw [ha,hb,Real.sqrt_mul s.pos.le,Complex.ofReal_mul]
    have hs : (√s.a : ℂ)^2 = s.a := by exact_mod_cast Real.sq_sqrt s.pos.le
    unfold c Change.factor
    linear_combination (norm := ring) Complex.exp (↑(s.t*p) * Complex.I) * (√p : ℂ) *
      h (s.a*p) * hs

theorem seed : ∃ v ∈ packets, v ≠ 0 := by
  let b : ContDiffBump (3:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let h := Complex.ofRealCLM ∘ (b : ℝ → ℝ)
  let w := fun p : ℝ ↦ (√p : ℂ) * h p
  have sm : ContDiff ℝ ∞ h := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hc : HasCompactSupport h := b.hasCompactSupport.comp_left (map_zero Complex.ofRealCLM)
  have c : Continuous w := (Complex.continuous_ofReal.comp Real.continuous_sqrt).mul sm.continuous
  have mw : MemLp w 2 := c.memLp_of_hasCompactSupport hc.mul_left
  let v : Particle := ⟨mw.toLp _,by
    filter_upwards [mw.coeFn_toLp] with p e hp
    rw [e]
    simp [w,Real.sqrt_eq_zero_of_nonpos hp]⟩
  refine ⟨v,⟨h,sm,hc,?_,mw.coeFn_toLp⟩,?_⟩
  · intro p hp
    have d := tsupport_comp_subset (map_zero Complex.ofRealCLM) (b : ℝ → ℝ) hp
    rw [b.tsupport_eq, Metric.mem_closedBall, Real.dist_eq] at d
    change |p - 3| ≤ 2 at d
    exact show 0 < p by linarith [(abs_le.mp d).1]
  · intro hz
    have he : w =ᵐ[volume] (0 : ℝ → ℂ) := by
      have hh : includeWave v = 0 := by rw [hz, map_zero]
      have hv : ⇑(includeWave v) =ᵐ[volume] w := mw.coeFn_toLp
      rw [hh] at hv
      exact hv.symm.trans (Lp.coeFn_zero _ _ _)
    have val := congrFun (eq_of_ae_eq he c continuous_const) 3
    have hb : b 3 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    simp [w,h,hb] at val

theorem dense : Dense (↑packets : Set Particle) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  refine (CurrentMomentum.irreducible packets.topologicalClosure packets.isClosed_topologicalClosure
    (fun s _ hx ↦ map_mem_closure (action s).continuous hx (fun _ h ↦ stable s h))).resolve_left ?_
  intro eq
  obtain ⟨v,hv,hn⟩ := seed
  have bad := packets.le_topologicalClosure hv
  rw [eq] at bad
  exact hn bad

theorem basis_in {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [SecondCountableTopology E] (S : Submodule ℂ E) (hd : Dense (↑S : Set E)) :
    ∃ (I : Set ℕ) (b : HilbertBasis I ℂ E), ∀ i, b i ∈ S := by
  let v : ℕ → E := fun n ↦ TopologicalSpace.denseSeq S n
  have hv : DenseRange v := hd.denseRange_val.comp (TopologicalSpace.denseRange_denseSeq S)
    continuous_subtype_val
  let g := gramSchmidtNormed ℂ v
  let I := {i | g i ≠ 0}
  let w : I → E := fun i ↦ g i
  have orth : Orthonormal ℂ w := gramSchmidtNormed_orthonormal' v
  have eq : Submodule.span ℂ (range w) = Submodule.span ℂ (range v) := by
    rw [← span_gramSchmidt ℂ v, ← span_gramSchmidtNormed_range (𝕜 := ℂ) v]
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨i.val,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      by_cases h : g i = 0
      · change g i ∈ Submodule.span ℂ (range w)
        rw [h]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨i,h⟩,rfl⟩
  have full : ⊤ ≤ (Submodule.span ℂ (range w)).topologicalClosure := by
    rw [eq]
    intro x _
    exact closure_mono (Submodule.subset_span (R := ℂ)) (hv x)
  refine ⟨I, HilbertBasis.mk orth full, ?_⟩
  rw [HilbertBasis.coe_mk]
  have sub : Submodule.span ℂ (range w) ≤ S := by
    rw [eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (TopologicalSpace.denseSeq S i).property
  exact fun i ↦ sub (Submodule.subset_span (mem_range_self i))

/-- The basis can be chosen with smooth, compact Fourier profiles
supported strictly inside the open positive momentum ray. -/
theorem exists_basis :
    ∃ (I : Set ℕ) (b : HilbertBasis I ℂ Particle) (g : I → 𝓢(ℝ,ℂ)),
      ∀ i, let h := fun p : ℝ ↦ 𝓕 (g i) (p / (-2*π))
           HasCompactSupport h ∧ tsupport h ⊆ Ioi 0 ∧
             ∀ᵐ p : ℝ, includeWave (b i) p = (√p : ℂ) * h p := by
  let _ : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨I,b,hb⟩ := basis_in packets dense
  have hyp : ∀ i, ∃ h : ℝ → ℂ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧
      tsupport h ⊆ Ioi 0 ∧ ∀ᵐ p : ℝ, includeWave (b i) p = (√p : ℂ) * h p := hb
  choose h hs hc ht he using hyp
  let u := Homeomorph.mulLeft₀ (-2*π) (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have su : ContDiff ℝ ∞ u := contDiff_const.mul contDiff_id
  let H := fun i ↦ ((hc i).comp_homeomorph u).toSchwartzMap ((hs i).comp su)
  refine ⟨I,b,fun i ↦ 𝓕⁻ (H i),fun i ↦ ?_⟩
  have id : (fun p : ℝ ↦ 𝓕 (𝓕⁻ (H i)) (p / (-2*π))) = h i := by
    funext p
    rw [FourierTransform.fourier_fourierInv_eq]
    change h i ((-2*π)*(p/(-2*π))) = _
    rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num) Real.pi_ne_zero)]
  dsimp only
  rw [id]
  refine ⟨hc i, ht i, ?_⟩
  filter_upwards [he i] with p hp
  exact hp.trans (congrArg ((√p : ℂ) * ·) (congrFun id p).symm)

end
end AreaAlgebra.CurrentBasis
