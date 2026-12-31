import AreaAlgebra.Window
import AreaAlgebra.Recovery

/-!
# Retaining the response of the recovered radiation

The one-particle matrix element and the Schwarz inequality for the
reference-preserving map are assumed in scalar form. The remainder is
controlled simultaneously over equivalent representatives of the same
local coherent state. The hard spectral estimates are inputs to the
window inequality.
-/

namespace AreaAlgebra.PacketRange

/-- Centering removes the vacuum diagonal. The off-diagonal matrix
element costs the square root of twice the vacuum variance. -/
theorem centered (p d n B V : ℝ)
    (hp : |p| ≤ B*n) (hd : |d| ≤ Real.sqrt V*n) :
    |p + Real.sqrt 2*d| ≤ (B+Real.sqrt (2*V))*n := by
  refine (abs_add_le p _).trans ?_
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [hp, mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg 2)]

/-- The measured response is independent of which coherent label is
chosen to represent the output state on the parent. -/
theorem allLabels {ι : Type*} [Nonempty ι] (n : ι → ℝ) (C z : ℝ)
    (hc : 0 ≤ C) (h : ∀ i, |z| ≤ C * n i) :
    |z| ≤ C * (⨅ i, n i) := by
  rcases hc.eq_or_lt with he|hp
  · obtain ⟨i⟩ := ‹Nonempty ι›
    simpa [← he] using h i
  rw [mul_comm, ← div_le_iff₀ hp]
  exact le_ciInf fun i ↦ (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using h i)

/-- The three normalized error allowances add before the spectral test. -/
theorem fit (a r d F η δ C q : ℝ) (hcal : |a-d| ≤ η)
    (hshape : |d-F| ≤ δ) (hr : |r| ≤ C*q) :
    |(a+r)-F| ≤ η+δ+C*q := by
  rw [show a+r-F = ((a-d)+(d-F))+r by ring]
  exact (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hcal hshape)) hr)

/-- Even without a spectral estimate, a zero loss and the single sample at
time zero and s = -1/4 force a range cost. -/
theorem zeroLoss (a r d η δ C q v : ℝ) (hv : 0 ≤ v)
    (hcal : |a-d| ≤ η) (hshape : |d-7/320| ≤ δ) (hr : |r| ≤ C*q)
    (test : ∀ t : ℝ, 2*t*(a+r) ≤ 0+t^2*v) :
    7/320-η-δ ≤ C*q := by
  have h := Recovery.quadratic _ _ _ hv test
  have hz : a+r = 0 := by nlinarith
  have hb := fit _ _ _ _ _ _ _ _ hcal hshape hr
  rw [hz] at hb
  norm_num at hb
  linarith

/-- Transfer a bound from an actual packet to the exponential cost, using
the integrated signal, leakage, sampling error and omitted tail estimates. -/
theorem packetCost (η δ B q V J : ℝ) (hv : 0 ≤ V) (hj : 0 ≤ J)
    (he : 0 < η+δ+(B+Real.sqrt (2*V))*q)
    (hs : η+δ+(B+Real.sqrt (2*V))*q ≤ 1/4915200)
    (h : ∀ L : ℝ, 256 ≤ L → ∃ x y : ℝ, 1/(3*L) ≤ x ∧
        |y| ≤ 10*Real.sqrt (V*J)*Real.exp (-(L/12)) ∧
        |x-y| ≤ 640*(η+δ) + 640*(B+Real.sqrt (2*V))*q +
          (1/2+10*Real.sqrt (V*J))*160*Real.exp (-(L/32))) :
    Real.exp (1/(122880*(η+δ+(B+Real.sqrt (2*V))*q))) ≤ V*J := by
  apply Window.cost _ _ _ he hs hv hj
  intro L hL
  obtain ⟨x,y,hx,hy,hxy⟩ := h L hL
  exact Window.assemble _ _ _ x y (Real.sqrt_nonneg _) hL hx hy (by linarith only [hxy])

/-- Translate the centered estimate into an energy per quantum using the
leading centered-packet normalization. B is a specified excursion. -/
theorem referenceScale (B V q r G hbar E : ℝ) (hr : 0 < r)
    (hg : 0 < G) (hh : 0 < hbar) (he : 0 < E)
    (hvB : Real.sqrt V ≤ B)
    (hb : B = Real.pi*r^2/(G*hbar))
    (hq : q ≤ hbar/(20*Real.pi*r*E)) :
    (B+Real.sqrt (2*V))*q ≤ (1+Real.sqrt 2)*r/(20*G*E) := by
  have hb0 : 0 ≤ B := (Real.sqrt_nonneg V).trans hvB
  have h := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ B+Real.sqrt (2*V))
  refine h.trans ?_
  have h1 : Real.sqrt (2*V) ≤ Real.sqrt 2 * B := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left hvB (Real.sqrt_nonneg _)
  apply (mul_le_mul_of_nonneg_right (add_le_add_right h1 B) (by positivity :
    0 ≤ hbar/(20*Real.pi*r*E))).trans
  rw [hb]
  field_simp
  linarith

end AreaAlgebra.PacketRange
