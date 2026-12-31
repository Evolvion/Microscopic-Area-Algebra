import AreaAlgebra.CurrentRemoval
import AreaAlgebra.CurrentRealField

/-!
# The real current on all vectors of finite translation energy

Both the image vector and the estimate are constructed in the full
occupation space. To use products of fields we then restrict the
operator to an invariant subspace of the form domain.
-/

open Filter MeasureTheory Real Set Topology
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
namespace AreaAlgebra.CurrentOperator
open CurrentFock CurrentMomentum CurrentQuadrature CurrentModes CurrentRemoval
noncomputable section

variable {ι : Type*} {b : HilbertBasis ι ℂ Particle} {x : Space ι} (e : Energy b x)
  (f : 𝓢(ℝ,ℝ))

def terms (b : HilbertBasis ι ℂ Particle) (f : 𝓢(ℝ,ℝ)) (x : Space ι) (m : Occ ι) (i : ι) :=
  b.repr (realPacket f) i * up i x m + conj (b.repr (realPacket f) i) * down i x m

def output (b : HilbertBasis ι ℂ Particle) (f : 𝓢(ℝ,ℝ)) (x : Space ι) : Wave ι :=
  fun m ↦ ∑' i, terms b f x m i

theorem series (b : HilbertBasis ι ℂ Particle) (f : 𝓢(ℝ,ℝ)) (x : Space ι) (m : Occ ι) :
    HasSum (terms b f x m) (output b f x m) := by
  have h : Summable (fun i ↦ b.repr (realPacket f) i * up i x m) := by
    apply summable_of_ne_finset_zero (s := m.support)
    intro i hi
    rw [up_zero i _ (not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hi)), mul_zero]
  exact (h.add (removed (b := b) (x := x) f m).summable).hasSum

theorem estimate (S : Finset (Occ ι)) :
    ∑ m ∈ S, ‖output b f x m‖^2 ≤
      (2 * (‖fourier f‖ * e.M) + ‖realPacket f‖ * ‖x‖)^2 := by
  have h := CurrentSmearing.field (b.repr (realPacket f)) x (series b f x)
    (removed f) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (e.estimate f) S
  rw [b.repr.norm_map] at h
  exact h

theorem mem (e : Energy b x) (f : 𝓢(ℝ,ℝ)) : Memℓp (output b f x) 2 := by
  rw [CurrentFinite.mem]
  exact summable_of_sum_le (fun _ ↦ sq_nonneg _) (estimate e f)

def applyField (e : Energy b x) (f : 𝓢(ℝ,ℝ)) : Space ι := ⟨_,mem e f⟩

theorem bound :
    ‖applyField e f‖ ≤ 2 * ‖fourier f‖ * e.M + ‖realPacket f‖ * ‖x‖ := by
  rw [mul_assoc]
  have pos : 0 ≤ e.M := Real.sqrt_nonneg _
  exact CurrentTruncation.norm_le (by positivity) (estimate e f)

theorem independent (e' : Energy b x) :
    applyField e f = applyField e' f := rfl

theorem add_packet (g : 𝓢(ℝ,ℝ)) : realPacket (f+g) = realPacket f + realPacket g := by
  apply includeWave.injective
  rw [map_add]
  apply Lp.ext
  filter_upwards [formula (f+g), formula f, formula g,
    Lp.coeFn_add (includeWave (realPacket f)) (includeWave (realPacket g))] with p ha hb hc hd
  rw [ha,hd,Pi.add_apply,hb,hc,← mul_add]
  unfold wave
  rw [map_add, FourierTransform.fourier_add]
  rfl

theorem scale_packet (a : ℝ) : realPacket (a • f) = (a:ℂ) • realPacket f := by
  apply includeWave.injective
  rw [map_smul]
  apply Lp.ext
  filter_upwards [formula (a • f), formula f,
    Lp.coeFn_smul (a:ℂ) (includeWave (realPacket f))] with p ha hb hc
  rw [ha,hc,Pi.smul_apply,smul_eq_mul,hb,mul_left_comm]
  have h : (a • f).postcompCLM Complex.ofRealCLM =
      (a:ℂ) • f.postcompCLM Complex.ofRealCLM := by
    ext1 x
    change (↑(a * f x) : ℂ) = a * (f x : ℂ)
    exact Complex.ofReal_mul _ _
  unfold wave
  rw [h, FourierTransform.fourier_smul]
  rfl

/-- Only domain properties occur here. There is no operator parameter. -/
structure Invariant (b : HilbertBasis ι ℂ Particle) (E : Submodule ℂ (Space ι)) where
  energy : ∀ x : E, Energy b x.1
  closed : ∀ f (x : E), applyField (energy x) f ∈ E

variable {E : Submodule ℂ (Space ι)}

def op (r : ∀ x : E, Energy b x.1) (f : 𝓢(ℝ,ℝ)) : E →ₗ[ℂ] Space ι where
  toFun x := applyField (r x) f
  map_add' x y := by
    apply lp.ext
    funext m
    change output b f (x.1 + y.1) m = output b f x.1 m + output b f y.1 m
    apply (series _ _ _ _).unique
    refine ((series b f x.1 m).add (series b f y.1 m)).congr_fun ?_
    intro i
    simp only [terms, lp.coeFn_add, map_add, Pi.add_apply]
    ring
  map_smul' c x := by
    apply lp.ext
    funext m
    change output b f (c • x.1) m = c * output b f x.1 m
    apply (series _ _ _ _).unique
    refine ((series b f x.1 m).mul_left c).congr_fun ?_
    intro i
    simp only [terms, lp.coeFn_smul, map_smul, Pi.smul_apply, smul_eq_mul]
    ring

def field (r : ∀ x : E, Energy b x.1) : 𝓢(ℝ,ℝ) →ₗ[ℝ] E →ₗ[ℂ] Space ι where
  toFun := op r
  map_add' f g := by
    apply LinearMap.ext
    intro x
    apply lp.ext
    funext m
    change output b (f+g) x.1 m = output b f x.1 m + output b g x.1 m
    apply (series _ _ _ _).unique
    refine ((series b f x.1 m).add (series b g x.1 m)).congr_fun ?_
    intro i
    simp only [terms, add_packet, map_add, lp.coeFn_add, Pi.add_apply]
    ring
  map_smul' a f := by
    apply LinearMap.ext
    intro x
    rw [RingHom.id_apply, LinearMap.smul_apply]
    apply lp.ext
    funext m
    change output b (a • f) x.1 m = a • output b f x.1 m
    rw [Complex.real_smul]
    apply (series _ _ _ _).unique
    refine ((series b f x.1 m).mul_left (a:ℂ)).congr_fun ?_
    intro i
    simp only [terms, scale_packet, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      map_mul, Complex.conj_ofReal]
    ring

def Invariant.J (h : Invariant b E) : 𝓢(ℝ,ℝ) →ₗ[ℝ] Module.End ℂ E where
  toFun f := (field h.energy f).codRestrict E (h.closed f)
  map_add' f g := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (DFunLike.congr_fun (map_add (field h.energy) f g) x)
  map_smul' c f := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (DFunLike.congr_fun (map_smul (field h.energy) c f) x)

theorem coordinates {d : CurrentQuadrature.Basis ι} (h : Invariant d.b E) :
    CurrentRealField.Coordinates d h.J := fun f x m ↦ series d.b f x.1 m

theorem Invariant.fourier (h : Invariant b E) : FourierBound h.J := by
  intro x
  refine ⟨2 * (h.energy x).M, ‖x‖, fun f ↦ ?_⟩
  have le := bound (h.energy x) f
  rw [fourier_norm, packet_norm, mul_right_comm, mul_comm _ ‖x.1‖] at le
  exact le

end
end AreaAlgebra.CurrentOperator
