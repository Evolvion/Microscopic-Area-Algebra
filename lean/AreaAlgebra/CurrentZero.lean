import AreaAlgebra.CurrentRemoval

/-!
# The kernel of positive momentum in occupation coordinates

When the energy vanishes, each removed particle has zero momentum
weight, so its wave function vanishes. Every nonempty occupation is
seen by at least one removal. This argument works at the open endpoint
p = 0 without a spectral gap.
-/

open Filter MeasureTheory Real Set
open scoped Classical
namespace AreaAlgebra.CurrentZero
open CurrentFock CurrentMomentum CurrentRemoval
noncomputable section

variable {ι : Type*} {b : HilbertBasis ι ℂ Particle} {x : Space ι} (e : Energy b x)

theorem weight (h : e.M = 0) (m : Occ ι) : e.w m = 0 := by
  have le := e.finite.sum_le_tsum {m} (fun _ _ ↦ sq_nonneg _)
  rw [← e.squared, h, zero_pow (by decide : (2:ℕ) ≠ 0), Finset.sum_singleton] at le
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm le (sq_nonneg _)))

theorem empty (h : e.M = 0) (m : Occ ι) : row b x m = 0 := by
  apply includeWave.injective
  rw [map_zero]
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  have hw : ∀ᵐ p : ℝ, e.w m p = 0 :=
    (Lp.eq_zero_iff_ae_eq_zero.mp (weight e h m))
  filter_upwards [e.weight m, hw, (row b x m).2] with p hp hz neg
  rcases le_or_gt p 0 with le|gt
  · exact neg le
  · exact (mul_eq_zero.mp (hp.symm.trans hz)).resolve_left
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr gt).ne')

theorem vanished (h : e.M = 0) (m : Occ ι) (hm : m ≠ 0) : x m = 0 := by
  have nonempty : ∃ i, m i ≠ 0 := by
    by_contra! h0
    exact hm (Finsupp.ext h0)
  obtain ⟨i,hi⟩ := nonempty
  have le := (atMode i m).mpr (Nat.pos_of_ne_zero hi)
  have he := row_coord b x (m - unit i) i
  rw [empty e h, map_zero, lp.coeFn_zero, Pi.zero_apply, down_apply, tsub_add_cancel_of_le le] at he
  exact (mul_eq_zero.mp he.symm).resolve_left
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')

theorem vacuum (h : e.M = 0) : x = x 0 • embed ι (state 0) := by
  apply lp.ext
  funext m
  change x m = x 0 * ket 0 m
  by_cases hm : m = 0
  · simp [ket,hm]
  · simp [ket,hm,vanished e h m hm]

end
end AreaAlgebra.CurrentZero
