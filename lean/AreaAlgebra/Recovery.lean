import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From a measured entropy test to one response vector

The recovery inequality, the expansions for coherent vectors and the packet
asymptotics are analytic inputs. The space X may be the free real vector
space on an arbitrary family of translated areas. No independence, choice of
reservoir, linear independence of the observables or finite rank is needed.
-/

open Filter

namespace AreaAlgebra.Recovery

/-- Average the two signs before removing the odd response. The log term is
the upper bound after Jensen's inequality, in the same normalization. -/
theorem signedTest (plus minus p q m n avg : ℝ)
    (hp : p - m ≤ plus) (hm : q - n ≤ minus)
    (hj : (m + n) / 2 ≤ avg) :
    (p + q) / 2 - avg ≤ (plus + minus) / 2 := by
  linarith

/-- Pass to a sequence realizing the entropy liminf at a fixed packet. -/
theorem passTest {ι : Type*} {l : Filter ι} [l.NeBot]
    {shift moment cost : ι → ℝ} {d v t j : ℝ}
    (hs : Tendsto shift l (nhds d)) (hm : Tendsto moment l (nhds (t^2*v)))
    (hc : Tendsto cost l (nhds j))
    (h : ∀ᶠ i in l, 2*t*shift i - moment i ≤ cost i) :
    2*t*d ≤ j + t^2*v := by
  have ha := le_of_tendsto_of_tendsto ((hs.const_mul (2*t)).sub hm) hc h
  linarith

/-- The packet limit comes second. Only pointwise convergence on tests is used. -/
theorem packetLimit {ι : Type*} {l : Filter ι} [l.NeBot]
    {d err : ι → ℝ} {z j v : ℝ}
    (hd : Tendsto d l (nhds z)) (he : Tendsto err l (nhds 0))
    (test : ∀ (i : ι) (t : ℝ), 2*t*(d i + err i) ≤ j + t^2*v) :
    ∀ t : ℝ, 2*t*z ≤ j + t^2*v := by
  intro t
  have a := le_of_tendsto ((hd.add he).const_mul (2*t))
    (Eventually.of_forall (fun i ↦ test i t))
  simpa only [add_zero] using a

/-- Optimization includes a zero-variance direction. -/
theorem quadratic (d v j : ℝ) (hv : 0 ≤ v)
    (test : ∀ t : ℝ, 2*t*d ≤ j + t^2*v) : d^2 ≤ j*v := by
  rcases hv.eq_or_lt with hz | hp
  · subst v
    by_cases h : d = 0
    · simp [h]
    have hn := test ((j+1)/(2*d))
    rw [mul_zero, add_zero, show 2*((j+1)/(2*d))*d = j+1 by field_simp] at hn
    linarith
  · have a := test (d/v)
    rw [show 2*(d/v)*d = 2*d^2/v by ring,
        show (d/v)^2*v = d^2/v by field_simp] at a
    rw [mul_div_assoc] at a
    have b : d^2/v ≤ j := by linarith
    exact (div_le_iff₀ hp).mp b

variable {X H : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every entropy-bounded linear response is a single Hilbert coefficient,
including on an infinite indexing set. First descend to the actual range
of A, then use Hahn--Banach and the real Hilbert representation theorem. -/
theorem represent (A : X →ₗ[ℝ] H) (D : X →ₗ[ℝ] ℝ) (j : ℝ) (hj : 0 ≤ j)
    (test : ∀ x t, 2*t*D x ≤ j + t^2*‖A x‖^2) :
    ∃ b : H, ‖b‖ ≤ Real.sqrt j ∧ ∀ x, D x = inner ℝ b (A x) := by
  have bd (x : X) : ‖D x‖ ≤ Real.sqrt j * ‖A x‖ := by
    have a := quadratic (D x) (‖A x‖^2) j (sq_nonneg _) (test x)
    rw [Real.norm_eq_abs]
    have h : |D x|^2 ≤ (Real.sqrt j * ‖A x‖)^2 := by
      rwa [sq_abs, mul_pow, Real.sq_sqrt hj]
    exact le_of_sq_le_sq h (by positivity)
  have equal {x y : X} (h : A x = A y) : D x = D y := by
    have a := bd (x-y)
    rw [map_sub, map_sub, h, sub_self, norm_zero, mul_zero] at a
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm a (norm_nonneg _)))
  let P := LinearMap.range A
  have pre (z : P) : ∃ x, A x = (z : H) := z.property
  choose f hf using pre
  let L : P →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ D (f z)
      map_add' := by
        intro u v
        rw [← map_add]
        apply equal
        rw [hf, map_add, hf, hf]
        rfl
      map_smul' := by
        intro r u
        change D (f (r • u)) = r • D (f u)
        rw [← map_smul]
        apply equal
        rw [hf, map_smul, hf]
        rfl }
  have bound (z : P) : ‖L z‖ ≤ Real.sqrt j * ‖z‖ := by
    have h := bd (f z)
    rw [hf] at h
    exact h
  let l := L.mkContinuous (Real.sqrt j) bound
  obtain ⟨g, hg, hgn⟩ := exists_extension_norm_eq P l
  refine ⟨(InnerProductSpace.toDual ℝ H).symm g, ?_, fun x ↦ ?_⟩
  · rw [LinearIsometryEquiv.norm_map, hgn]
    exact l.opNorm_le_bound (Real.sqrt_nonneg _) bound
  · rw [InnerProductSpace.toDual_symm_apply]
    let z : P := ⟨A x, LinearMap.mem_range_self A x⟩
    exact (equal (hf z)).symm.trans (hg z).symm

end AreaAlgebra.Recovery
