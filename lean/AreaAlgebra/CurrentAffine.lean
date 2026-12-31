import AreaAlgebra.CurrentLevel
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Real MeasureTheory MeasureTheory.Measure
open scoped FourierTransform ContDiff

/-!
# Irreducibility of the positive-momentum affine action

We use square-integrable momentum wave functions on the line, zero
almost everywhere on the nonpositive half-line. The input is the
Fourier formula for the matrix coefficients of translations of
dilates. The Fourier convention in Mathlib parametrizes the translation
by −2π times the frequency. This still ranges over every translation.

The proof tests an integrable function against Schwartz functions to
obtain Fourier uniqueness. Fubini and the change of scale in momentum
then show that two nonzero vectors cannot have all coefficients zero.
-/

namespace AreaAlgebra.CurrentAffine

/-- Fourier uniqueness for integrable complex functions on the line.
The function itself need not have any points of continuity. -/
theorem fourierUnique {f : ℝ → ℂ} (hf : Integrable f)
    (zero : ∀ t, 𝓕 f t = 0) : ∀ᵐ p : ℝ, f p = 0 := by
  have test (g : SchwartzMap ℝ ℂ) :
      ∫ p, 𝓕 g p • f p = ∫ t, g t • 𝓕 f t := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
      (μ := volume) (L := innerₗ ℝ) continuous_fourierChar continuous_inner g.integrable hf
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
  intro g smooth compact
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ g) := compact.comp_left rfl
  have hs : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  have h := test (𝓕⁻ (hc.toSchwartzMap hs))
  rw [FourierTransform.fourier_fourierInv_eq] at h
  simpa [zero] using h

/-- Square-integrable wave functions in the momentum coordinate. -/
abbrev Wave := ↥(Lp ℂ 2 (volume : Measure ℝ))

/-- The overlap before Fourier transformation. The nonzero factor
√a of a unitary dilation is kept outside the transform. -/
noncomputable def overlap (x y : Wave) (a p : ℝ) : ℂ :=
  star (y p) * x (a*p)

theorem integrableOverlap (x y : Wave) {a : ℝ} (ha : 0 < a) :
    Integrable (overlap x y a) := by
  have scale : MemLp (⇑x) 2 (map (fun p ↦ a*p) volume) := by
    rw [Real.map_volume_mul_left ha.ne']
    exact (Lp.memLp x).smul_measure ENNReal.ofReal_ne_top
  exact (Lp.memLp y).star.integrable_mul
    (scale.comp_of_map (measurable_const.mul measurable_id).aemeasurable)

/-- Swap the dilation and momentum quantifiers before choosing a point
of nonvanishing. The exceptional set can depend on the dilation. -/
theorem swapScale (x y : Wave)
    (zero : ∀ a : ℝ, 0 < a → ∀ᵐ p : ℝ, overlap x y a p = 0) :
    ∀ᵐ p : ℝ, ∀ᵐ a : ℝ, a ≤ 0 ∨ y p = 0 ∨ x (a*p) = 0 := by
  have hm : MeasurableSet {z : ℝ × ℝ | z.1 ≤ 0 ∨ y z.2 = 0 ∨ x (z.1*z.2) = 0} := by
    exact (measurableSet_le measurable_fst measurable_const).union
      ((measurableSet_eq_fun ((Lp.stronglyMeasurable y).measurable.comp measurable_snd)
          measurable_const).union
        (measurableSet_eq_fun ((Lp.stronglyMeasurable x).measurable.comp
          (measurable_fst.mul measurable_snd)) measurable_const))
  apply (ae_ae_comm (p := fun a p ↦ a ≤ 0 ∨ y p = 0 ∨ x (a*p) = 0) hm).mp
  filter_upwards with a
  rcases le_or_gt a 0 with ha | ha
  · exact Filter.Eventually.of_forall fun _ ↦ Or.inl ha
  · filter_upwards [zero a ha] with p hp
    right
    simpa [overlap, mul_eq_zero] using hp

/-- At fixed positive momentum p, the dilation parameter takes ap
through all positive momenta and preserves null sets in both directions. -/
theorem unscale {x : ℝ → ℂ} (mx : Measurable x) {p : ℝ} (hp : 0 < p)
    (vanish : ∀ᵐ a : ℝ, a ≤ 0 ∨ x (a*p) = 0) :
    ∀ᵐ q : ℝ, q ≤ 0 ∨ x q = 0 := by
  have hm : MeasurableSet {q : ℝ | q ≤ 0 ∨ x q = 0} :=
    (measurableSet_le measurable_id measurable_const).union
      (measurableSet_eq_fun mx measurable_const)
  rw [← Real.smul_map_volume_mul_right hp.ne']
  apply ae_smul_measure
  apply (ae_map_iff (measurable_id.mul measurable_const).aemeasurable hm).mpr
  filter_upwards [vanish] with a ha
  exact ha.imp_left fun h ↦ mul_nonpos_of_nonpos_of_nonneg h hp.le

variable {G S : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  {U : S → G ≃ₗᵢ[ℂ] G}

/-- The family contains the affine action in the positive-momentum
model. No injectivity of the choice of wave functions is needed. -/
structure Data (U : S → G ≃ₗᵢ[ℂ] G) where
  ψ : G → Wave
  positive : ∀ x, ∀ᵐ p : ℝ, p ≤ 0 → ψ x p = 0
  coeff : ∀ a : ℝ, 0 < a → ∀ t : ℝ, ∃ s : S, ∀ x y,
    inner ℂ y (U s x) = (√a : ℂ) * 𝓕 (overlap (ψ x) (ψ y) a) t

/-- Derive the coefficient model from the usual action on positive
momenta in an isometric realization. The isometry need not be onto. -/
def Data.ofAction (ψ : G →ₗᵢ[ℂ] Wave)
    (pos : ∀ x, ∀ᵐ p : ℝ, p ≤ 0 → ψ x p = 0)
    (act : ∀ a : ℝ, 0 < a → ∀ τ : ℝ, ∃ s : S, ∀ x, ∀ᵐ p : ℝ, 0 < p →
      ψ (U s x) p = Complex.exp (↑(τ*p) * Complex.I) * (√a : ℂ) * ψ x (a*p)) :
    Data U where
  ψ := ψ
  positive := pos
  coeff := by
    intro a ha t
    obtain ⟨s,hs⟩ := act a ha (-2*π*t)
    refine ⟨s, fun x y ↦ ?_⟩
    rw [← ψ.inner_map_map, L2.inner_def, Real.fourier_real_eq_integral_exp_smul,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hs x, pos y] with p hp hy
    dsimp only [overlap]
    rcases le_or_gt p 0 with h | h
    · simp [hy h]
    rw [hp h, RCLike.inner_apply', starRingEnd_apply, smul_eq_mul,
      show -2*π*t*p = -2*π*p*t by ring]
    ring

/-- One unitary suffices to show that a zero wave function represents
the zero vector, by testing against the image of the vector itself. -/
theorem faithful (d : Data U) {x : G} (zero : ∀ᵐ p : ℝ, d.ψ x p = 0) : x = 0 := by
  obtain ⟨s,hs⟩ := d.coeff 1 zero_lt_one 0
  have hz : overlap (d.ψ x) (d.ψ (U s x)) 1 =ᵐ[volume] 0 := by
    filter_upwards [zero] with p hp
    simp [overlap, hp]
  have h := hs x (U s x)
  rw [(U s).inner_map_map, Real.fourier_congr_ae hz] at h
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  simpa [Real.fourier_eq] using h

/-- Every nonzero vector has total affine orbit. -/
theorem total (d : Data U) {x y : G} (hx : x ≠ 0)
    (orth : ∀ s, inner ℂ y (U s x) = 0) : y = 0 := by
  have zero (a : ℝ) (ha : 0 < a) : ∀ᵐ p : ℝ, overlap (d.ψ x) (d.ψ y) a p = 0 := by
    apply fourierUnique (integrableOverlap _ _ ha)
    intro t
    obtain ⟨s,hs⟩ := d.coeff a ha t
    have nz : (√a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne'
    exact (mul_eq_zero.mp ((hs x y).symm.trans (orth s))).resolve_left nz
  apply faithful d
  filter_upwards [swapScale _ _ zero, d.positive y] with p hp hy
  by_contra hn
  have pos : 0 < p := lt_of_not_ge (fun h ↦ hn (hy h))
  have vanish : ∀ᵐ a : ℝ, a ≤ 0 ∨ d.ψ x (a*p) = 0 :=
    hp.mono fun _ h ↦ h.imp_right fun h' ↦ h'.resolve_left hn
  apply hx
  apply faithful d
  have mx := (Lp.stronglyMeasurable (d.ψ x)).measurable
  filter_upwards [unscale mx pos vanish, d.positive x] with q hq h
  exact hq.elim h id

variable [CompleteSpace G]

/-- A closed invariant subspace containing a nonzero vector has zero
orthogonal complement and hence is the entire one-particle space. -/
theorem irreducible (d : Data U) : CurrentLevel.Irreducible U := by
  intro W hc stable
  by_cases h : W = ⊥
  · exact Or.inl h
  right
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  let : CompleteSpace W := hc.completeSpace_coe
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro y hy
  exact total d hx' fun s ↦ (W.mem_orthogonal' y).mp hy _ (stable s x hx)

end AreaAlgebra.CurrentAffine
