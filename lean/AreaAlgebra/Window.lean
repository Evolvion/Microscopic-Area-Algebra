import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit precision and information cost

The scalar bounds are for a Gaussian in time and the second derivative of
a modulated squared sinc in the scan coordinate. The translation spectral
theorem, Fourier transform laws, integration by parts and the packet limit
are outside this module. The scale and accuracy constants below are exact.
-/

namespace AreaAlgebra.Window

/-- After reserving half the temporal Gaussian for the polynomial prefactor,
the square completion works on both halves of the cone. -/
theorem separated (L ω k u : ℝ) (hc : |k| ≤ |ω|) (hu : 1 ≤ |u|) :
    L^2/12 + k^2/8 ≤ (ω^2+(k-L*u)^2)/4 := by
  have ha := pow_le_pow_left₀ (abs_nonneg _) hc 2
  have hb := pow_le_pow_left₀ zero_le_one hu 2
  rw [sq_abs, sq_abs] at ha
  rw [one_pow, sq_abs] at hb
  nlinarith only [ha, mul_le_mul_of_nonneg_left hb (sq_nonneg L), sq_nonneg (3*k-2*L*u)]

/-- Pointwise spectral multiplier after convolution with a frequency u.
The mixing law is a probability supported on 1 ≤ |u| ≤ 3. -/
theorem leakage (L ω k u : ℝ) (hL : 256 ≤ L) (hc : |k| ≤ |ω|) (hu : 1 ≤ |u|) :
    Real.sqrt (Real.pi/L) * (k^2/L) * Real.exp (-((ω^2+(k-L*u)^2)/(4*L))) ≤
      Real.exp (-(L/12)) := by
  have hl : 0 < L := by linarith
  have hb : Real.sqrt (Real.pi/L) ≤ 1/8 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, (div_le_iff₀ hl).mpr ?_⟩
    linarith [Real.pi_lt_d2]
  have sep : k^2/(8*L) - ((ω^2+(k-L*u)^2)/(4*L)) ≤ -(L/12) := by
    field_simp
    linarith [separated L ω k u hc hu]
  have hb' : Real.sqrt (Real.pi/L) * (k^2/L) ≤ Real.exp (k^2/(8*L)) := by
    have hh := mul_le_mul_of_nonneg_right hb (show 0 ≤ k^2/L by positivity)
    rw [show 1/8*(k^2/L) = k^2/(8*L) by ring] at hh
    linarith only [hh, Real.add_one_le_exp (k^2/(8*L))]
  apply (mul_le_mul_of_nonneg_right hb' (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Real.exp_le_exp, ← sub_eq_add_neg]
  exact sep

/-- Envelope norm from the three Plancherel bounds on b and its derivatives. -/
theorem variation (L : ℝ) (hL : 256 ≤ L) :
    2*Real.pi*(9+12/Real.sqrt L+6/L) ≤ 64 := by
  have hl : 0 < L := by linarith
  have h : 16 ≤ Real.sqrt L := Real.le_sqrt_of_sq_le (by linarith)
  have hp := Real.sqrt_pos.mpr hl
  have h1 : 12/Real.sqrt L ≤ 3/4 := (div_le_iff₀ hp).mpr (by linarith)
  have h2 : 6/L ≤ 3/128 := (div_le_iff₀ hl).mpr (by linarith)
  calc
    _ ≤ 2*(3.15 : ℝ)*(9+3/4+3/128) := by
      gcongr
      exact Real.pi_lt_d2.le
    _ ≤ _ := by norm_num

/-- Near contact the displacement of the endpoint is quadratic in time. -/
theorem endpoint (t r : ℝ) (ht : t^2 ≤ 1/4) (hr : 0 ≤ r) (he : r^2+t^2=1) :
    3*(1-r)^2 ≤ t^4 := by
  have h : 3 ≤ (1+r)^2 := by nlinarith
  have hh : t^4 = (1-r)^2 * (1+r)^2 := by
    rw [show t^4 = (t^2)^2 by ring, show t^2 = (1-r)*(1+r) by nlinarith, mul_pow]
  rw [hh, mul_comm ((1-r)^2)]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

/-- Bound the contribution of the near endpoint. The input B is the
Gaussian-damped characteristic function at L times the endpoint. -/
theorem nearEndpoint (L t r B : ℝ) (hl : 0 < L)
    (ht : t^2 ≤ 1/4) (hr : 0 ≤ r) (he : r^2+t^2=1)
    (hb : B ≤ 1) (hB : 1-B ≤ (L+25*L^2/12)*(1-r)^2) :
    1-r*B ≤ 8*t^2 + (L+25*L^2/12)*t^4/3 := by
  have hu : r ≤ 1 := by nlinarith [sq_nonneg t]
  have hh := mul_le_mul_of_nonneg_left (endpoint t r ht hr he)
    (show 0 ≤ L+25*L^2/12 by positivity)
  have hr' : 1-r ≤ t^2 := by nlinarith
  nlinarith only [hh,hB,hr',mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hb),sq_nonneg t]

/-- Outside the near interval even a negative endpoint of unit size is safe. -/
theorem farEndpoint (t z : ℝ) (ht : 1/4 ≤ t^2) (hz : -1 ≤ z) :
    1-z ≤ 8*t^2 := by linarith

/-- Insert the second and fourth moments of the time Gaussian and the
bounds on the negative endpoint and on the integral of the spatial bump. -/
theorem signal (L : ℝ) (hl : 256 ≤ L) :
    1/3 ≤ 1 - 8*(1/(2*L)) - (L+25*L^2/12)*(3/(4*L^2))/3 -
        Real.exp (-L) - 2*Real.pi/L := by
  have hp : 0 < L := by linarith
  have hex : Real.exp (-L) ≤ 1/L := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hp (by linarith [Real.add_one_le_exp L])
  have he : (L+25*L^2/12)*(3/(4*L^2))/3 = 1/(4*L)+25/48 := by
    field_simp
    ring
  rw [he]
  have h : 2*Real.pi/L ≤ 7/L :=
    div_le_div_of_nonneg_right (by linarith [Real.pi_lt_d2]) hp.le
  have h' : 1/L ≤ 1/256 := one_div_le_one_div_of_le (by norm_num) hl
  rw [show 1/(2*L)=1/L/2 by ring, show 1/(4*L)=1/L/4 by ring]
  rw [show 7/L=7*(1/L) by ring] at h
  linarith only [hex,h,h']

/-- The measured signals of an admissible model obey this inequality. -/
def test (η M L : ℝ) : Prop :=
  1/(3*L) ≤ 640*η + 1610*(1+M)*Real.exp (-(L/32))

/-- The lower pairing, in-box error, tail, and cone leakage are the
four inputs. No sign hypothesis on the model pairing is required. -/
theorem assemble (η M L x y : ℝ) (hm : 0 ≤ M) (hl : 256 ≤ L)
    (hx : 1/(3*L) ≤ x)
    (hy : |y| ≤ 10*M*Real.exp (-(L/12)))
    (he : |x-y| ≤ 640*η + (1/2+10*M)*160*Real.exp (-(L/32))) :
    test η M L := by
  have he' : Real.exp (-(L/12)) ≤ Real.exp (-(L/32)) := Real.exp_le_exp.mpr (by linarith)
  have hb := hy.trans (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 10*M))
  unfold test
  linarith only [hx,le_abs_self y,hb,le_abs_self (x-y),he,Real.exp_pos (-(L/32))]

/-- The exponential dominates the explicit prefactor from this point on. -/
theorem prefactor (L : ℝ) (hl : 1280 ≤ L) : 19320*L ≤ Real.exp (L/64) := by
  have h : (5/2 : ℝ)^20 ≤ Real.exp 20 := by
    rw [show Real.exp 20 = (Real.exp 1)^20 by
      simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 20]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  rw [show L/64 = 20 + (L/64 - 20) by ring, Real.exp_add]
  apply le_trans _ (mul_le_mul h (Real.add_one_le_exp (L/64-20))
    (by linarith) (Real.exp_pos _).le)
  linarith only [hl]

theorem fixedScale (η M L : ℝ) (hl : 1280 ≤ L) (ha : 3840*η*L ≤ 1)
    (h : test η M L) : Real.exp (L/64) ≤ M := by
  have hp : 0 < L := by linarith
  unfold test at h
  have hh : 1 ≤ 9660*L*(1+M)*Real.exp (-(L/32)) := by
    field_simp at h
    linarith only [h,ha]
  have h1 := mul_le_mul_of_nonneg_right hh (Real.exp_pos (L/32)).le
  rw [one_mul, mul_assoc (9660*L*(1+M)), ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, mul_one] at h1
  have h2 := mul_le_mul_of_nonneg_right (prefactor L hl) (Real.exp_pos (L/64)).le
  rw [← Real.exp_add, show L/64 + L/64 = L/32 by ring] at h2
  have hh' : 2*Real.exp (L/64) ≤ 1+M := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [h1,h2]
  linarith [Real.one_le_exp_iff.mpr (by positivity : 0 ≤ L/64)]

theorem cost (η V J : ℝ) (he : 0 < η) (hsmall : η ≤ 1/4915200)
    (hv : 0 ≤ V) (hj : 0 ≤ J) (h : ∀ L : ℝ, 256 ≤ L → test η (Real.sqrt (V*J)) L) :
    Real.exp (1/(122880*η)) ≤ V*J := by
  let L := 1/(3840*η)
  have hl : 1280 ≤ L := by unfold L; rw [le_div_iff₀ (by positivity)]; linarith
  have he' : 3840*η*L ≤ 1 := by unfold L; field_simp; exact le_rfl
  have hh := fixedScale _ _ _ hl he' (h L (by linarith))
  have hs := pow_le_pow_left₀ (Real.exp_pos _).le hh 2
  rw [Real.sq_sqrt (mul_nonneg hv hj), sq, ← Real.exp_add,
      show L/64+L/64 = 1/(122880*η) by unfold L; ring] at hs
  exact hs

/-- An exact arithmetic consequence at one finite test scale. -/
theorem exampleCost (η V J : ℝ) (he : η ≤ 1/10^7)
    (hv : 0 ≤ V) (hj : 0 ≤ J) (h : test η (Real.sqrt (V*J)) 2048) :
    (10:ℝ)^41 < V*J := by
  have he64 : (543/200 : ℝ)^64 ≤ Real.exp 64 := by
    rw [show Real.exp 64 = (Real.exp 1)^64 by
      simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 64]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  have bound : (7/2 : ℝ)*10^20 < Real.sqrt (V*J) := by
    unfold test at h
    rw [show (2048:ℝ)/32=64 by norm_num, Real.exp_neg, ← div_eq_mul_inv] at h
    have hh : (1/(3*2048)-640*η)*Real.exp 64 ≤ 1610*(1+Real.sqrt (V*J)) :=
      (le_div_iff₀ (Real.exp_pos _)).mp (by linarith only [h])
    have hn : 0 ≤ 1/(3*2048)-640*η := by linarith
    have hl := mul_le_mul_of_nonneg_left he64 hn
    linarith only [hh,hl,he]
  have hs := pow_lt_pow_left₀ bound (by norm_num) (by decide : 2 ≠ (0:ℕ))
  rw [Real.sq_sqrt (mul_nonneg hv hj)] at hs
  exact lt_trans (by norm_num : (10:ℝ)^41 < ((7/2 : ℝ)*10^20)^2) hs

end AreaAlgebra.Window
