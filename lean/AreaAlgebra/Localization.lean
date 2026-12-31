import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy of a packet in an enclosing ball

On a line of centers a, the expectation of the conjugate translation
generator is c + 2 a β + a² M. Positivity holds at every center. Relative
entropy for a ball of radius δ around the packet is nonnegative, so
c ≤ δ² M. This module derives the parent lapse and the limit of ratios
from these inputs. It does not construct the conformal representation.
-/

open Filter

namespace AreaAlgebra.Localization

/-- Two displaced positivity tests control the linear term in the charge. -/
theorem firstMoment (M δ c β : ℝ) (hd : 0 < δ)
    (hc : c ≤ δ^2*M) (hq : ∀ a : ℝ, 0 ≤ c + 2*a*β + a^2*M) :
    |β| ≤ δ*M := by
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ hd
    nlinarith only [hc, hq δ]
  · apply le_of_mul_le_mul_left _ hd
    nlinarith only [hc, hq (-δ)]

/-- The parent may be off center. The error is uniform up to the inner
edge of its rim, in the same normalization as the free energy M. -/
theorem parent (M δ c β R d s : ℝ) (hm : 0 ≤ M) (hd : 0 < δ)
    (hx : 0 ≤ d) (hin : d + δ ≤ R)
    (hc : c ≤ δ^2*M) (hq : ∀ a : ℝ, 0 ≤ c + 2*a*β + a^2*M)
    (hs : 2*R*s = R^2*M - (c + 2*d*β + d^2*M)) :
    |s - (R^2 - d^2)/(2*R) * M| ≤ δ*M := by
  have hr : 0 < R := by linarith
  have h0 : 0 ≤ c := by simpa using hq 0
  obtain ⟨hl,hu⟩ := abs_le.mp (firstMoment M δ c β hd hc hq)
  have he : 2*R*(s - (R^2 - d^2)/(2*R) * M) = -(c + 2*d*β) := by
    field_simp
    linarith only [hs]
  have hL := mul_le_mul_of_nonneg_left hl hx
  have hU := mul_le_mul_of_nonneg_left hu hx
  have gap := mul_le_mul_of_nonneg_right hin (show 0 ≤ δ*M by positivity)
  have nonneg : 0 ≤ δ^2*M := by positivity
  apply abs_le.mpr
  constructor <;> apply le_of_mul_le_mul_left _ (show 0 < 2*R by positivity) <;>
    linarith only [h0, hc, hL, hU, gap, he, nonneg]

/-- At fixed positive lapse N, both the normalized one-particle norm and
the normalized area response have the required limits. -/
theorem packet {ι : Type*} {l : Filter ι} {M δ s f d : ι → ℝ} {N D : ℝ}
    (hn : 0 < N) (hm : Tendsto M l (nhds 1)) (hw : Tendsto δ l (nhds 0))
    (hf : Tendsto f l (nhds 0)) (hd : Tendsto d l (nhds D))
    (hs : ∀ᶠ i in l, |s i - N*M i| ≤ δ i*M i) :
    Tendsto s l (nhds N) ∧ Tendsto (fun i ↦ f i/s i) l (nhds 0) ∧
    Tendsto (fun i ↦ d i/s i) l (nhds (D/N)) := by
  have hb : Tendsto (fun i ↦ δ i*M i) l (nhds 0) := by
    simpa using hw.mul hm
  have he : Tendsto (fun i ↦ s i - N*M i) l (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun i ↦ -(δ i*M i)) l (nhds 0) by simpa using hb.neg) hb ?_ ?_
    · exact hs.mono (fun _ h ↦ (abs_le.mp h).1)
    · exact hs.mono (fun _ h ↦ (abs_le.mp h).2)
  have ht : Tendsto s l (nhds N) := by
    simpa only [sub_add_cancel, mul_one, zero_add] using he.add (hm.const_mul N)
  have ft := hf.div ht hn.ne'
  rw [zero_div] at ft
  exact ⟨ht, ft, hd.div ht hn.ne'⟩

end AreaAlgebra.Localization
