import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory MeasureTheory.Measure Real

/-!
# Translation-fixed vectors in the current Fock space

The sector labelled n has n + 1 momentum coordinates. Its wave functions
lie in Lebesgue L² after zero extension from positive momenta. For each
nonzero time, a fixed wave function would be supported on countably many
hyperplanes of total momentum. These have measure zero even on the full
space, so no support or permutation symmetry assumption is required.
-/

namespace AreaAlgebra.CurrentGround

abbrev Mom (n : ℕ) := Fin (n+1) → ℝ
abbrev Sector (n : ℕ) := ↥(Lp ℂ 2 (volume : Measure (Mom n)))

/-- Each level of total momentum is a translate of a proper linear subspace. -/
theorem levelNull (n : ℕ) (r : ℝ) : volume {p : Mom n | ∑ i, p i = r} = 0 := by
  let F : Mom n →ₗ[ℝ] ℝ := ∑ i : Fin (n+1), LinearMap.proj i
  have act (p : Mom n) : F p = ∑ i, p i := by
    simp [F, LinearMap.sum_apply]
  have axis (u : ℝ) : F (Pi.single 0 u) = u := by simp [act, Pi.single_apply]
  have proper : F.ker ≠ ⊤ := by
    intro h
    have e := axis 1
    rw [LinearMap.ker_eq_top.mp h, LinearMap.zero_apply] at e
    exact zero_ne_one e
  have lev : {p : Mom n | ∑ i, p i = r} =
      (fun p ↦ p + -Pi.single 0 r) ⁻¹' (F.ker : Set (Mom n)) := by
    ext p
    change (∑ i, p i) = r ↔ F (p + -Pi.single 0 r) = 0
    rw [map_add, map_neg, axis, act, ← sub_eq_add_neg, sub_eq_zero]
  rw [lev, measure_preimage_add_right]
  exact addHaar_submodule _ _ proper

/-- The possible resonances of a single translation have null union. -/
theorem phase (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    ∀ᵐ p : Mom n, Complex.exp (↑(t * ∑ i, p i) * Complex.I) ≠ 1 := by
  have avoid : ∀ᵐ p : Mom n, ∀ k : ℤ, ∑ i, p i ≠ (k:ℝ)*(2*π)/t := by
    apply ae_all_iff.mpr
    intro k
    rw [ae_iff]
    simpa only [ne_eq, not_not] using levelNull n ((k:ℝ)*(2*π)/t)
  filter_upwards [avoid] with p hp
  intro h
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp h
  apply hp k
  rw [eq_div_iff ht, mul_comm _ t]
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ Complex.I_ne_zero
  push_cast at hk ⊢
  rwa [mul_assoc (k:ℂ)]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {T : ℝ → H →ₗᵢ[ℂ] H} {Ω : H}

/-- The domain need not be complete. We use its vacuum coefficient and
the usual sector norms, with combinatorial factors absorbed in ψ. -/
structure Data (T : ℝ → H →ₗᵢ[ℂ] H) (Ω : H) where
  ψ : ∀ n : ℕ, H → Sector n
  unit : ‖Ω‖ = 1
  parseval : ∀ v, HasSum (fun n ↦ ‖ψ n v‖^2) (‖v‖^2 - ‖inner ℂ Ω v‖^2)
  action : ∀ n t v, ∀ᵐ p : Mom n,
    ψ n (T t v) p = Complex.exp (↑(t * ∑ i, p i) * Complex.I) * ψ n v p

/-- A fixed vector has zero component in each sector with at least one particle. -/
theorem sectorZero (s : Data T Ω) {t : ℝ} (ht : t ≠ 0)
    {v : H} (fix : T t v = v) (n : ℕ) : s.ψ n v = 0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [s.action n t v, phase n ht] with p h hp
  rw [fix] at h
  change s.ψ n v p = 0
  by_contra hn
  exact hp ((mul_eq_right₀ hn).mp h.symm)

/-- Parseval and the equality case of Cauchy--Schwarz recover the
vacuum coefficient from invariance at just one nonzero time. -/
theorem fixedAt (s : Data T Ω) {t : ℝ} (ht : t ≠ 0)
    {v : H} (fix : T t v = v) : v = inner ℂ Ω v • Ω := by
  have hz : HasSum (fun n ↦ ‖s.ψ n v‖^2) 0 := by
    simp [sectorZero s ht fix]
  have eq := sub_eq_zero.mp ((s.parseval v).unique hz)
  have he : ‖inner ℂ Ω v‖ = ‖Ω‖ * ‖v‖ := by
    rw [s.unit, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eq.symm
  have hv := ((norm_inner_eq_norm_tfae ℂ Ω v).out 1 2).mp he
  have ho : Ω ≠ 0 := norm_ne_zero_iff.mp (ne_zero_of_eq_one s.unit)
  simpa [inner_self_eq_norm_sq_to_K, s.unit] using hv.resolve_left ho

theorem fixed (s : Data T Ω) {v : H} (fix : ∀ t, T t v = v) : ∃ z : ℂ, v = z • Ω :=
  ⟨inner ℂ Ω v, fixedAt s one_ne_zero (fix 1)⟩

end AreaAlgebra.CurrentGround
