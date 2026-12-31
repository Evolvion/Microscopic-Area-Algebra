import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Current norm after orthogonal compression

The line fields and locality are analytic inputs. The companion modules
check local cancellation and pair contractions. We use the underlying real
space in the application. In particular the norm equality is derived from
the two projections of the stress, not assumed.
-/

open Filter Topology
namespace AreaAlgebra.CurrentCompression

/-- A fixed positive dyadic band cannot have nonzero mass in a finite
dilation-invariant spectral measure. -/
theorem bandZero {m b : ℝ} (hm : 0 ≤ m)
    (bands : ∀ n : ℕ, (n : ℝ) * m ≤ b) : m = 0 := by
  by_contra h
  have hp := lt_of_le_of_ne hm (Ne.symm h)
  obtain ⟨n, hn⟩ := exists_nat_gt (b/m)
  exact (not_lt_of_ge (bands n)) ((div_lt_iff₀ hp).mp hn)

/-- The positive-frequency Wick term has central charge one. -/
theorem pairFactor {p : ℝ} (hp : p ≠ 0) (s : ℝ) :
    2 * (1/(4*p))^2 * (s^3/6) = s^3/(48*p^2) := by
  field_simp
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem twoProjections {a u v : H}
    (huv : inner ℝ u v = 0) (ha : inner ℝ u a = ‖u‖^2)
    (hb : inner ℝ v a = ‖v‖^2) :
    ‖a‖^2 = ‖u‖^2 + ‖v‖^2 + ‖u + v - a‖^2 := by
  rw [norm_sub_sq_real, norm_add_sq_real, inner_add_left, huv, ha, hb]
  ring

/-- Once the two compressed-current projections are identified, the
intercept one and the anomaly exhaust the norm of the original stress. -/
theorem saturation {a u v : H} {η t N : ℝ}
    (hη : 0 < η) (hmax : η ≤ 1) (ht : 0 < t) (hN : 0 < N)
    (huv : inner ℝ u v = 0) (ha : inner ℝ u a = ‖u‖^2)
    (hb : inner ℝ v a = ‖v‖^2)
    (hu : ‖u‖^2 = N) (hv : ‖v‖^2 = 12*t^2*N/η)
    (h : ‖a‖^2 = (1 + 12*t^2)*N) :
    η = 1 ∧ a = u + v := by
  have he := twoProjections huv ha hb
  rw [h, hu, hv] at he
  have hl : 12*t^2*N/η ≤ 12*t^2*N := by
    nlinarith [sq_nonneg ‖u + v - a‖]
  have hpos : 0 < 12*t^2*N := by positivity
  have hone : η = 1 := le_antisymm hmax (by
    apply (mul_le_mul_iff_right₀ hpos).mp
    rw [mul_one]
    exact (div_le_iff₀ hη).mp hl)
  refine ⟨hone, ?_⟩
  rw [hone, div_one] at he
  have hz : ‖u + v - a‖^2 = 0 := by nlinarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))).symm

theorem noLoss {x y : H} (proj : inner ℝ y x = ‖y‖^2)
    (he : ‖y‖^2 = ‖x‖^2) : y = x := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real, proj, he]
  ring

omit [InnerProductSpace ℝ H] in
/-- The anchor limit is used one weight at a time. Orthogonal
decomposition of the limiting vector then gives the mass sum. -/
theorem sumRule {ι : Type*} {μ : ι → ℝ} {a : ι → H}
    {M c t : ℝ} (hm : 0 < M) (ht : 0 < t) (hc : c = 1 + 12*t^2)
    (components : ∀ j, ‖a j‖^2 = μ j * M)
    (total : HasSum (fun j ↦ ‖a j‖^2) (M/t^2)) :
    HasSum μ (12/(c-1)) := by
  simp_rw [components] at total
  have h := total.div_const M
  simp only [mul_div_cancel_right₀ _ hm.ne'] at h
  convert h using 1
  rw [hc, add_sub_cancel_left]
  field_simp

end AreaAlgebra.CurrentCompression
