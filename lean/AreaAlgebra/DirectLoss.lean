import AreaAlgebra.ConeTest
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Direct loss at finite energy

Locality and the Weyl relations supply equality of coherent characteristic
functions for nearby times and amplitudes. We cancel the vacuum Gaussian,
differentiate the resulting phases, and pass the real Hilbert lower bound
to the infimum over representatives. The conformal charge identity and
the calibrated scan enter as separate inputs.
-/

open Filter Topology Real

namespace AreaAlgebra.DirectLoss

/-! ## The pairing and its infimum -/

/-- Varying the amplitude removes the periodic ambiguity in a Weyl phase. -/
theorem phase (a b : ℝ)
    (h : ∀ᶠ u in 𝓝 (0 : ℝ), sin (u*a) = sin (u*b)) : a = b := by
  have hd (c : ℝ) : HasDerivAt (fun u : ℝ ↦ sin (u*c)) c 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const c).sin
  exact (hd a).unique ((hd b).congr_of_eventuallyEq h)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The derivative acts on the translated test alone. In particular
there is no energy-domain hypothesis on the competing label g. -/
theorem localPairing (f g w : E) (path : ℝ → E) (hd : HasDerivAt path w 0)
    (heq : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ u in 𝓝 (0 : ℝ),
      sin (u * inner ℝ g (path t)) = sin (u * inner ℝ f (path t))) :
    inner ℝ g w = inner ℝ f w := by
  have hd' (z : E) : HasDerivAt (fun t ↦ inner ℝ z (path t)) (inner ℝ z w) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) z).inner ℝ hd
  exact (hd' g).unique ((hd' f).congr_of_eventuallyEq
    (heq.mono fun _ h ↦ phase _ _ h))

/-- The energy pairing of every representative is fixed. With parent
radius 20r the reciprocal bound involves the energy-weighted frequency
‖Hf‖² / ⟨f,Hf⟩ rather than the carrier of a chosen envelope. -/
theorem representative (f g w : E) (s r : ℝ)
    (he : 0 < inner ℝ f w) (hs : 0 < s) (hr : 0 < r)
    (hp : s ≤ 20*π*r*inner ℝ f w) (hg : inner ℝ g w = inner ℝ f w) :
    1/(20*π*(r*(‖w‖^2 / inner ℝ f w))) ≤ ‖g‖^2/s := by
  have hw : w ≠ 0 := by
    rintro rfl
    simp at he
  have hw' := norm_pos_iff.mpr hw
  have hc := pow_le_pow_left₀ he.le (hg.symm.le.trans (real_inner_le_norm g w)) 2
  rw [mul_pow] at hc
  rw [← mul_div_assoc, ← mul_div_assoc, div_div_eq_mul_div, one_mul,
    div_le_div_iff₀ (by positivity) hs]
  calc
    _ ≤ inner ℝ f w * (20*π*r*inner ℝ f w) := mul_le_mul_of_nonneg_left hp he.le
    _ = 20*π*r*(inner ℝ f w)^2 := by ring
    _ ≤ 20*π*r*(‖g‖^2*‖w‖^2) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

/-- A lower bound survives the infimum over all labels inducing the
same parent state, without assuming that any minimizer exists. -/
theorem localNorm {ι : Type*} [Nonempty ι] (g : ι → E) (f w : E) (path : ℝ → E)
    (s r : ℝ) (he : 0 < inner ℝ f w) (hs : 0 < s) (hr : 0 < r)
    (hp : s ≤ 20*π*r*inner ℝ f w) (hd : HasDerivAt path w 0)
    (heq : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ u in 𝓝 (0 : ℝ),
      sin (u * inner ℝ (g i) (path t)) = sin (u * inner ℝ f (path t))) :
    1/(20*π*(r*(‖w‖^2 / inner ℝ f w))) ≤ ⨅ i, ‖g i‖^2/s :=
  le_ciInf fun i ↦ representative f (g i) w s r he hs hr hp
    (localPairing f (g i) w path hd (heq i))

/-! ## Eliminating the variance -/

/-- From any product floor and a residual error budget e allocated to
the recovered coefficient, eliminate V. Here x is radius times the
energy-weighted frequency. -/
theorem eliminate (x B V J q e t : ℝ)
    (hx : 0 < x) (hb : 0 ≤ B) (hv : 0 ≤ V) (hj : 0 ≤ J) (he : 0 < e)
    (hrange : V ≤ B^2) (hq : 1/(20*π*x) ≤ q)
    (hbudget : (B+√(2*V))*q ≤ e) (hcost : t < V*J) :
    t*(1+√2)^2/(20*π*e)^2/x^2 < J := by
  have hC : (1+√2)*√V ≤ B+√(2*V) := by
    rw [add_mul, one_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact add_le_add_left (Real.sqrt_le_iff.mpr ⟨hb,hrange⟩) _
  have h := (mul_le_mul hC hq (by positivity) (by positivity)).trans hbudget
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)] at h
  have cap : (1+√2)*√V ≤ 20*π*e*x := h.trans_eq (by ring)
  have cap2 := pow_le_pow_left₀ (by positivity) cap 2
  rw [mul_pow, Real.sq_sqrt hv, mul_pow (20*π*e)] at cap2
  rw [div_lt_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  calc
    _ < (V*J)*(1+√2)^2 := mul_lt_mul_of_pos_right hcost (by positivity)
    _ = (1+√2)^2*V*J := by ring
    _ ≤ (20*π*e)^2*x^2*J := mul_le_mul_of_nonneg_right cap2 hj
    _ = _ := by ring

/-- Round the coefficient down using rational bounds on π and √2. -/
theorem coefficient :
    (295*10^13 : ℝ) < 2*10^10*(1+√2)^2/(20*π*(1/10000))^2 := by
  have ha : (1414:ℝ)/1000 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hb : π ≤ 3142/1000 := by linarith only [Real.pi_lt_d4]
  calc
    (295*10^13 : ℝ) < 2*10^10*(1+1414/1000)^2/(20*(3142/1000)*(1/10000))^2 := by
      norm_num
    _ ≤ _ := by gcongr

/-! ## Coherent labels and the two frequency scales -/

section

attribute [local instance] InnerProductSpace.complexToReal

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Weyl characteristic function in a coherent state. The signed
amplitude parameter absorbs the factor of two in the Weyl phase. -/
noncomputable def characteristic (g z : K) (u : ℝ) : ℂ :=
  Complex.exp ((↑(u * (inner ℂ g z).im) : ℂ) * Complex.I) *
    Complex.exp (-((‖z‖ : ℂ)^2)/2)

/-- The nonzero vacuum Gaussian cancels. Multiplication by minus i
identifies the symplectic test with a real Hilbert inner product. -/
theorem weylTest (f g z : K) (u : ℝ) (h : characteristic g z u = characteristic f z u) :
    sin (u * inner ℝ g (-Complex.I • z)) = sin (u * inner ℝ f (-Complex.I • z)) := by
  unfold characteristic at h
  have he := congrArg Complex.im (mul_right_cancel₀ (Complex.exp_ne_zero _) h)
  have hr (a : K) : inner ℝ a (-Complex.I • z) = (inner ℂ a z).im := by
    rw [real_inner_eq_re_inner ℂ, inner_smul_right, RCLike.re_to_complex]
    simp [Complex.mul_re]
  rw [hr, hr]
  simpa only [Complex.exp_ofReal_mul_I_im] using he

/-- Differentiating the rotated orbit of a label of energy derivative
iHf gives Hf in the underlying real Hilbert space. -/
theorem rotatedOrbit (path : ℝ → K) (w : K) (hd : HasDerivAt path (Complex.I • w) 0) :
    HasDerivAt (fun t ↦ -Complex.I • path t) w 0 := by
  simpa only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
    Pi.smul_def] using hd.const_smul (-Complex.I)

/-- The area variance is bounded by the squared centered operator range.
The vector o is the unit reference vector. -/
theorem varianceBound {Y : Type*} [Nonempty Y] (A : Y → K →L[ℂ] K)
    (o : K) (ho : ‖o‖ = 1) (B : ℝ) (hB : ∀ i, ‖A i‖ ≤ B) :
    (⨆ i, ‖A i o‖^2) ≤ B^2 := by
  apply ciSup_le
  intro i
  have h := (A i).le_opNorm o
  rw [ho, mul_one] at h
  exact pow_le_pow_left₀ (norm_nonneg _) (h.trans (hB i)) 2

/-- Use both positivity of the inversion charge c and its local upper
bound. The label f itself supplies the upper bound for the infimum. -/
theorem squeeze {ι : Type*} [Nonempty ι] (g : ι → K) (f w : K) (path : ℝ → K)
    (s r d c : ℝ) (he : 0 < (inner ℂ f w).re) (hr : 0 < r)
    (hd₀ : 0 ≤ d) (hd₁ : d < 20*r) (hc : 0 ≤ c) (hu : c ≤ d^2 * (2*π*(inner ℂ f w).re))
    (hs : 2*(20*r)*s = (20*r)^2 * (2*π*(inner ℂ f w).re) - c)
    (hf : ∃ i, g i = f) (hd : HasDerivAt path (Complex.I • w) 0)
    (heq : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ u in 𝓝 (0 : ℝ),
      characteristic (g i) (path t) u = characteristic f (path t) u) :
    1/(20*π*(r*(‖w‖^2 / (inner ℂ f w).re))) ≤ (⨅ i, ‖g i‖^2/s) ∧
    (⨅ i, ‖g i‖^2/s) ≤
      1/(20*π*r*((inner ℂ f w).re / ‖f‖^2)*(1-(d/(20*r))^2)) := by
  have hfn : f ≠ 0 := by rintro rfl; simp at he
  have hnf := norm_pos_iff.mpr hfn
  have hθ : 0 < 1-(d/(20*r))^2 := by
    rw [sub_pos, sq_lt_one_iff_abs_lt_one, abs_of_nonneg (by positivity)]
    exact (div_lt_one (by positivity)).mpr hd₁
  have hL : 20*π*r*(inner ℂ f w).re*(1-(d/(20*r))^2) ≤ s := by
    apply le_of_mul_le_mul_left _ (show 0 < 40*r by positivity)
    field_simp
    linarith only [hs, hu]
  have hU : s ≤ 20*π*r*(inner ℂ f w).re := by
    apply le_of_mul_le_mul_left _ (show 0 < 40*r by positivity)
    linarith only [hs, hc]
  have hs₀ : 0 < s := lt_of_lt_of_le (by positivity) hL
  refine ⟨localNorm g f w _ s r he hs₀ hr hU (rotatedOrbit path w hd)
    (fun i ↦ (heq i).mono fun t ht ↦ ht.mono fun u h ↦ weylTest f (g i) (path t) u h), ?_⟩
  have hb : BddBelow (Set.range fun i ↦ ‖g i‖^2/s) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i,rfl⟩
    positivity
  obtain ⟨i,hi⟩ := hf
  refine (ciInf_le hb i).trans ?_
  rw [hi, div_le_div_iff₀ hs₀ (by positivity), one_mul]
  exact (show _ = 20*π*r*(inner ℂ f w).re*(1-(d/(20*r))^2) by field_simp).trans_le hL

/-- The frequency ratio is one plus the relative variance of the
one-particle frequency in the normalized packet. -/
theorem frequencyRatio (f w : K) (k : ℝ) (hk : k = (inner ℂ f w).re / ‖f‖^2)
    (he : 0 < (inner ℂ f w).re) :
    (‖w‖^2 / (inner ℂ f w).re)/k = 1 + ‖w-k • f‖^2/(‖f‖^2*k^2) := by
  have hfn : f ≠ 0 := by rintro rfl; simp at he
  have hnf := norm_pos_iff.mpr hfn
  have h0 : 0 < k := by rw [hk]; positivity
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm f w,
    real_inner_eq_re_inner ℂ, RCLike.re_to_complex, norm_smul, Real.norm_of_nonneg h0.le, hk]
  field_simp
  ring

/-- Single-packet implication from the local Weyl tests through the
last row of the time-averaged scan. The variable η is the total error. -/
theorem tableLoss {ι : Type*} [Nonempty ι] (g : ι → K) (f w : K) (path : ℝ → K)
    (s r B V J η : ℝ) (he : 0 < (inner ℂ f w).re) (hs : 0 < s) (hr : 0 < r)
    (hp : s ≤ 20*π*r*(inner ℂ f w).re) (hd : HasDerivAt path (Complex.I • w) 0)
    (heq : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ u in 𝓝 (0 : ℝ),
      characteristic (g i) (path t) u = characteristic f (path t) u)
    (hb : 0 ≤ B) (hv : 0 ≤ V) (hj : 0 ≤ J) (hrange : V ≤ B^2)
    (hbudget : (B+√(2*V))*(⨅ i, ‖g i‖^2/s) ≤ η) (hη : η ≤ 1/10000)
    (hscan : 1043/10^7 ≤ η + 21/(20*cosh 25)*√(V*J)) :
    295*10^13/(r*(‖w‖^2 / (inner ℂ f w).re))^2 < J := by
  have hw : w ≠ 0 := by
    rintro rfl
    simp at he
  have hw' := norm_pos_iff.mpr hw
  have hq := localNorm g f w _ s r he hs hr hp (rotatedOrbit path w hd)
    (fun i ↦ (heq i).mono fun t ht ↦ ht.mono fun u hu ↦ weylTest f (g i) (path t) u hu)
  have hc := ConeTest.tableCost η _ (Real.sqrt_nonneg _) hη hscan
  rw [Real.sq_sqrt (mul_nonneg hv hj)] at hc
  exact lt_trans (div_lt_div_of_pos_right coefficient (by positivity))
    (eliminate _ _ _ _ _ _ _ (by positivity) hb hv hj (by norm_num) hrange hq
      (hbudget.trans hη) hc)

end

/-- Within this frequency window the lower bound is greater than one. -/
theorem threshold (x J : ℝ) (hx : 0 < x) (hcap : x ≤ 54000000)
    (hloss : 295*10^13/x^2 < J) : 1 < J := by
  apply lt_trans _ hloss
  rw [lt_div_iff₀ (by positivity), one_mul]
  exact lt_of_le_of_lt (pow_le_pow_left₀ hx.le hcap 2) (by norm_num)

/-! ## Radius units -/

/-- Change from the centered area excursion B to its linearized radius
Δ. The support factor z is 1−(d/(20r))² in the two-sided estimate. -/
theorem radiusBounds (r G ℏ B V ξ Δ k κ z q : ℝ)
    (hr : 0 < r) (hg : 0 < G) (hh : 0 < ℏ) (hb : 0 < B)
    (hξ : ξ = 1+√(2*V)/B) (hΔ : 8*π*r*Δ = 4*G*ℏ*B)
    (hk : 0 < k) (hκ : 0 < κ) (hz : 0 < z)
    (hl : 1/(20*π*(r*κ)) ≤ q) (hu : q ≤ 1/(20*π*r*k*z)) :
    ξ*Δ/(10*G*ℏ*κ) ≤ (B+√(2*V))*q ∧
    (B+√(2*V))*q ≤ ξ*Δ/(10*G*(ℏ*k)*z) := by
  have hd : Δ = G*ℏ*B/(2*π*r) := by
    rw [eq_div_iff (by positivity)]
    linarith only [hΔ]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ B+√(2*V)))
    rw [hξ, hd]
    field_simp
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ B+√(2*V))) ?_
    rw [hξ, hd]
    field_simp
    linarith

/-- The small-error budget constrains ξΔ from above, whereas vanishing
loss enforces a lower bound involving the support correction. -/
theorem radiusTests (G ℏ ξ Δ k κ z e η δ : ℝ)
    (hg : 0 < G) (hh : 0 < ℏ) (hξ : 0 < ξ)
    (hk : 0 < k) (hκ : 0 < κ) (hz : 0 < z)
    (hl : ξ*Δ/(10*G*ℏ*κ) ≤ e) (hu : e ≤ ξ*Δ/(10*G*(ℏ*k)*z)) :
    (e ≤ 1/10000 → ξ*Δ ≤ 1/1000*G*ℏ*κ) ∧
    (7/320-η-δ ≤ e → 10*z/ξ*(7/320-η-δ) ≤ Δ/(G*(ℏ*k))) := by
  constructor
  · intro he
    have h := (div_le_iff₀ (by positivity)).mp (hl.trans he)
    linarith only [h]
  · intro he
    have h := (le_div_iff₀ (by positivity)).mp (he.trans hu)
    field_simp
    linarith only [h]

/-- Worst-case limiting lower bound in the zero-loss radius test. -/
theorem radiusMinimum (B V : ℝ) (hb : 0 < B) (hv : V ≤ B^2) :
    906/10000 ≤ 7/(32*(1+√(2*V)/B)) := by
  have hs : √(2*V)/B ≤ 14143/10000 := by
    rw [div_le_iff₀ hb, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith only [hv, sq_nonneg B]
  rw [le_div_iff₀ (by positivity)]
  linarith only [hs]

/-! ## The sub-Planckian energy-weighted frequency window -/

/-- Write R = r / ℓ_P, x = r k_eff. The tested error fixes an
allowance e for the actual combined excursion and variance term. -/
theorem planckWindow (R x B V q e : ℝ)
    (hx : 0 < x) (hcut : x ≤ R) (hb : 0 ≤ B) (hV : V ≤ B^2)
    (hl : 1/(20*π*x) ≤ q) (he : (B+√(2*V))*q ≤ e) :
    (1+√2)*√V ≤ B+√(2*V) ∧ B+√(2*V) ≤ 20*√π*e*√(π*R^2) := by
  have hr := hx.trans_le hcut
  have hc : 0 ≤ B+√(2*V) := by positivity
  have h := (mul_le_mul_of_nonneg_left hl hc).trans he
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)] at h
  have he' : 0 ≤ e := (mul_nonneg hc ((by positivity : 0 ≤ 1/(20*π*x)).trans hl)).trans he
  constructor
  · rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), add_mul, one_mul]
    exact add_le_add_left (Real.sqrt_le_iff.mpr ⟨hb,hV⟩) _
  · rw [Real.sqrt_mul pi_pos.le, Real.sqrt_sq hr.le]
    calc
      _ ≤ e * (20 * π * R) := h.trans (by gcongr)
      _ = 20 * √π * e * (√π * R) := by
        rw [show 20 * √π * e * (√π * R) = 20 * e * R * (√π)^2 by ring, Real.sq_sqrt pi_pos.le]
        ring

/-- Two distinct allocations. The bound at 58 parts per million
uses both reservations, while the other spends the whole allowance. -/
theorem varianceWindows (V S : ℝ) (hv : 0 ≤ V) (hs : 0 < S) :
    ((1+√2)*√V ≤ 20*√π*(58/10^6)*√S →
        √V < 852/10^6*√S ∧ V < 726/10^9*S) ∧
    ((1+√2)*√V ≤ 20*√π*(1/10^4)*√S → V < 216/10^8*S) := by
  have hl : 14142/10000 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hu : √π ≤ 17725/10000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_lt_d4]⟩
  have h1 := mul_le_mul_of_nonneg_right hl (sqrt_nonneg V)
  have h2 := mul_le_mul_of_nonneg_right hu (sqrt_nonneg S)
  have hp := Real.sqrt_pos.mpr hs
  constructor
  · intro h
    have h3 : √V < 852/10^6*√S := by linarith only [h1,h2,hp,h]
    have h4 := pow_lt_pow_left₀ h3 (sqrt_nonneg V) (by decide : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt hv, Real.sq_sqrt hs.le] at h4
    exact ⟨h3, by linarith only [h4,hs]⟩
  · intro h
    have h3 : √V < 1469/10^6*√S := by linarith only [h1,h2,hp,h]
    have h4 := pow_lt_pow_left₀ h3 (sqrt_nonneg V) (by decide : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt hv, Real.sq_sqrt hs.le] at h4
    linarith only [h4,hs]

end AreaAlgebra.DirectLoss
