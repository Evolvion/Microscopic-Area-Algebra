import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp uniform error for two binary readouts

The targets are the yes projections of x Z ± y X. Uniform error
means absolute probability error on every complex qubit density
matrix. The lower bound allows biased marginals and uses only the
restriction to pure states in the XZ plane. Four explicit effects
attain it. A positive unital compression of commuting effects gives
a joint measurement, and an eight-dimensional dilation realizes
every such measurement.

The final results apply the qubit calculation to a family of blocks.
The identification of the oscillator blocks and their overlaps, the
physical direct sum and the energy estimates are external inputs.
-/

open Matrix
open scoped Matrix ComplexOrder

namespace AreaAlgebra.JointReadout

/-! ## The Pauli plane -/

abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ

noncomputable def Z : Qubit := !![1, 0; 0, -1]
noncomputable def X : Qubit := !![0, 1; 1, 0]

theorem pauli : star Z = Z ∧ star X = X ∧ Z*Z = 1 ∧ X*X = 1 ∧ Z*X = -(X*Z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Z, X, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]

noncomputable def observable (x y : ℝ) : Qubit := x • Z + y • X

noncomputable def yes (x y : ℝ) : Qubit := (1/2:ℝ) • (1 + observable x y)

def State (ρ : Qubit) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

noncomputable def born (ρ A : Qubit) : ℝ := (ρ*A).trace.re

noncomputable def mass (A : Qubit) : ℝ := A.trace.re / 2
noncomputable def z (A : Qubit) : ℝ := born Z A / 2
noncomputable def t (A : Qubit) : ℝ := born X A / 2

theorem observableSquared (x y : ℝ) :
    observable x y * observable x y = (x^2+y^2) • (1:Qubit) := by
  obtain ⟨_,_,hz,hx,ha⟩ := pauli
  simp only [observable, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, hz, hx, ha,
    smul_add, smul_smul, smul_neg, mul_comm y x, sq, add_smul]
  abel

theorem yesProjection {x y : ℝ} (h : x^2+y^2 = 1) : IsStarProjection (yes x y) := by
  constructor
  · show yes x y * yes x y = yes x y
    have hs := observableSquared x y
    rw [h, one_smul] at hs
    rw [yes, smul_mul_assoc, mul_smul_comm, mul_add, mul_one, add_mul, one_mul, hs,
      add_comm (observable x y) 1, ← two_smul ℝ, smul_smul, smul_smul]
    norm_num
  · show star (yes x y) = yes x y
    simp [yes, observable, star_smul, pauli.1, pauli.2.1]

theorem yesTrace (x y : ℝ) : (yes x y).trace = 1 := by
  simp [yes, observable, Z, X, trace_fin_two, Complex.real_smul]

theorem yesState {x y : ℝ} (h : x^2+y^2 = 1) : State (yes x y) := by
  have hp := yesProjection h
  refine ⟨?_, yesTrace x y⟩
  have hs := Matrix.posSemidef_conjTranspose_mul_self (yes x y)
  rwa [← Matrix.star_eq_conjTranspose, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] at hs

theorem bornAdd (A B C : Qubit) : born A (B+C) = born A B + born A C := by
  simp [born, mul_add]

theorem bornSmul (A B : Qubit) (r : ℝ) : born A (r • B) = r * born A B := by
  simp [born]

theorem bornYes (A : Qubit) (u v : ℝ) :
    born (yes u v) A = mass A + u * z A + v * t A := by
  simp [yes, observable, born, mass, z, t, add_mul]
  ring

theorem yesMoments (x y : ℝ) :
    mass (yes x y) = 1/2 ∧ z (yes x y) = x/2 ∧ t (yes x y) = y/2 := by
  refine ⟨by rw [mass, yesTrace, Complex.one_re], ?_, ?_⟩ <;>
    simp only [z, t, born, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp [yes, observable, Z, X] <;> ring

theorem bornTarget {ρ : Qubit} (hρ : State ρ) (x y : ℝ) :
    born ρ (yes x y) = 1/2 + x * z ρ + y * t ρ := by
  rw [born, trace_mul_comm, ← born, bornYes, mass, hρ.2, Complex.one_re]

/-! ## Exact restriction to the Pauli plane -/

theorem direction {a b k : ℝ} (h : ∀ u v : ℝ, u^2+v^2 = 1 → u*a+v*b ≤ k) :
    Real.sqrt (a^2+b^2) ≤ k := by
  let r := Real.sqrt (a^2+b^2)
  have hr : r^2 = a^2+b^2 := Real.sq_sqrt (by positivity)
  change r ≤ k
  by_cases h0 : r = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg b]
    rw [h0]
    simpa [ha] using h 1 0 (by norm_num)
  have hs : (a/r)^2 + (b/r)^2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← hr, div_self (pow_ne_zero _ h0)]
  have he : a/r*a + b/r*b = r := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← sq, ← sq, ← hr, sq,
      mul_div_cancel_right₀ _ h0]
  rw [← he]
  exact h (a/r) (b/r) hs

theorem effectDisk {A : Qubit} (hA : A.PosSemidef) :
    Real.sqrt ((z A)^2 + (t A)^2) ≤ mass A := by
  apply direction
  intro u v huv
  have hp := yesProjection (show (-u)^2+(-v)^2 = 1 by simpa using huv)
  let D := yes (-u) (-v)
  have h := (hA.conjTranspose_mul_mul_same D).trace_nonneg
  rw [← star_eq_conjTranspose, hp.isSelfAdjoint.star_eq, trace_mul_comm, ← mul_assoc,
    hp.isIdempotentElem.eq] at h
  have ht : 0 ≤ born D A := (Complex.nonneg_iff.mp h).1
  unfold D at ht
  rw [bornYes] at ht
  linarith only [ht]

theorem effectBounds {A : Qubit} (hA : A.PosSemidef) :
    |z A| ≤ mass A ∧ |t A| ≤ mass A := by
  have h := effectDisk hA
  constructor
  · rw [← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))).trans h
  · rw [← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))).trans h

/-- The probability hypothesis is quantified over all complex density
matrices. Its restriction to the two opposite pure states in each
direction also controls any scalar bias of the approximating effect. -/
def Uniform (A : Qubit) (x y ε : ℝ) : Prop :=
  ∀ ρ : Qubit, State ρ → |born ρ (yes x y) - born ρ A| ≤ ε

theorem projectedError {A : Qubit} {x y ε : ℝ} (h : Uniform A x y ε) :
    Real.sqrt ((x-2*z A)^2 + (y-2*t A)^2) + |1-2*mass A| ≤ 2*ε := by
  apply le_sub_iff_add_le.mp
  apply direction
  intro u v huv
  have hp := h _ (yesState huv)
  have hn := h _ (yesState (show (-u)^2+(-v)^2 = 1 by simpa using huv))
  obtain ⟨hm,hz,ht⟩ := yesMoments x y
  rw [bornYes, bornYes, hm, hz, ht, abs_le] at hp hn
  by_cases hb : 0 ≤ 1 - 2*mass A
  · rw [abs_of_nonneg hb]
    linarith only [hp.2]
  · rw [abs_of_neg (not_le.mp hb)]
    linarith only [hn.1]

theorem projectedLength {A : Qubit} {x y ε : ℝ} (h : Uniform A x y ε) :
    Real.sqrt ((x-2*z A)^2 + (y-2*t A)^2) ≤ 2*ε :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans (projectedError h)

theorem diagonalBound {a b k : ℝ} (h : Real.sqrt (a^2+b^2) ≤ k) :
    |a+b| ≤ Real.sqrt 2 * k ∧ |a-b| ≤ Real.sqrt 2 * k := by
  have hk := (Real.sqrt_nonneg _).trans h
  have he := (Real.sqrt_le_iff.mp h).2
  have ht : (Real.sqrt 2 * k)^2 = 2*k^2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  constructor <;> apply le_of_sq_le_sq _ (by positivity) <;> rw [sq_abs, ht] <;>
    nlinarith only [he, sq_nonneg (a-b), sq_nonneg (a+b)]

/-! ## The four-outcome witness -/

/-- The first sign is the reported result for the first question. -/
structure Joint where
  pp : Qubit
  pn : Qubit
  np : Qubit
  nn : Qubit

def Joint.Valid (G : Joint) : Prop :=
  G.pp.PosSemidef ∧ G.pn.PosSemidef ∧ G.np.PosSemidef ∧ G.nn.PosSemidef ∧
  G.pp + G.pn + G.np + G.nn = 1

noncomputable def Joint.first (G : Joint) := G.pp + G.pn
noncomputable def Joint.second (G : Joint) := G.pp + G.np

def Joint.Reads (G : Joint) (x y ε : ℝ) : Prop :=
  Uniform G.first x y ε ∧ Uniform G.second x (-y) ε

theorem normalized {G : Joint} (h : G.Valid) :
    mass G.pp + mass G.pn + mass G.np + mass G.nn = 1 ∧
    z G.pp + z G.pn + z G.np + z G.nn = 0 ∧
    t G.pp + t G.pn + t G.np + t G.nn = 0 := by
  have he := h.2.2.2.2
  have hm := congrArg mass he
  have hz := congrArg z he
  have ht := congrArg t he
  simp [mass, trace_fin_two, add_div] at hm
  simp [z, t, bornAdd, add_div] at hz ht
  have h0 : born Z 1 = 0 ∧ born X 1 = 0 := by simp [born, Z, X, trace_fin_two]
  exact ⟨by unfold mass; simp only [trace_fin_two, Complex.add_re]; linarith only [hm],
    by unfold z; linarith only [hz,h0.1], by unfold t; linarith only [ht,h0.2]⟩

theorem signedMoments {G : Joint} (h : G.Valid) :
    2*z G.first = z G.pp + z G.pn - z G.np - z G.nn ∧
    2*t G.first = t G.pp + t G.pn - t G.np - t G.nn ∧
    2*z G.second = z G.pp - z G.pn + z G.np - z G.nn ∧
    2*t G.second = t G.pp - t G.pn + t G.np - t G.nn := by
  obtain ⟨_,hz,ht⟩ := normalized h
  simp only [Joint.first, Joint.second, z, t, bornAdd] at *
  exact ⟨by linarith only [hz], by linarith only [ht],
    by linarith only [hz], by linarith only [ht]⟩

/-- In the sum of (a+b)z + (a-b)t, each outcome contributes
just one coordinate, bounded by its mass. -/
theorem score {G : Joint} (h : G.Valid) :
    2*z G.first + 2*t G.first + 2*z G.second - 2*t G.second ≤ 2 := by
  have hm := (normalized h).1
  obtain ⟨ha,hb,hc,hd⟩ := signedMoments h
  obtain ⟨hpp,hpn,hnp,hnn,_⟩ := h
  have hu := (abs_le.mp (effectBounds hpp).1).2
  have hv := (abs_le.mp (effectBounds hpn).2).2
  have hw := (abs_le.mp (effectBounds hnp).2).1
  have hx := (abs_le.mp (effectBounds hnn).1).1
  linarith only [hm,ha,hb,hc,hd,hu,hv,hw,hx]

noncomputable def threshold (x y : ℝ) := (x+y-1)/(2*Real.sqrt 2)

theorem scoreBound {G : Joint} {x y ε : ℝ} (h : G.Valid) (ha : G.Reads x y ε) :
    2*(x+y) ≤ 2 + 4*Real.sqrt 2*ε := by
  have hf := (abs_le.mp (diagonalBound (projectedLength ha.1)).1).2
  have hs := (abs_le.mp (diagonalBound (projectedLength ha.2)).2).2
  linarith only [score h,hf,hs]

theorem exclusion {G : Joint} {x y ε : ℝ} (h : G.Valid) (ha : G.Reads x y ε) :
    threshold x y ≤ ε := by
  unfold threshold
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [scoreBound h ha]

/-! ## Exact attainment -/

noncomputable def weight (x y : ℝ) : ℝ := (1+x-y)/2

/-- Measure Z with probability p and report equal signs. In the
remaining branch measure X and report opposite signs. -/
noncomputable def mixture (p : ℝ) : Joint :=
  ⟨p • yes 1 0, (1-p) • yes 0 1, (1-p) • yes 0 (-1), p • yes (-1) 0⟩

theorem weightInterval {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x^2+y^2 = 1) :
    0 ≤ weight x y ∧ weight x y ≤ 1 ∧ 1 ≤ x+y := by
  unfold weight
  have ha : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hb : y ≤ 1 := by nlinarith [sq_nonneg x]
  exact ⟨by linarith, by linarith, by nlinarith [mul_nonneg hx hy]⟩

theorem opposite (x y : ℝ) : yes x y + yes (-x) (-y) = 1 := by
  have he : observable (-x) (-y) = -observable x y := by
    simp [observable, add_comm]
  rw [yes, yes, he, ← smul_add, add_add_add_comm, add_neg_cancel, add_zero,
    ← two_smul ℝ, smul_smul]
  norm_num

theorem mixtureValid {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) : (mixture p).Valid := by
  have hq := sub_nonneg.mpr hp'
  have hz : yes 1 0 + yes (-1) 0 = 1 := by simpa using opposite 1 0
  have hx : yes 0 1 + yes 0 (-1) = 1 := by simpa using opposite 0 1
  refine ⟨(yesState (x:=1) (y:=0) (by norm_num)).1.smul hp,
    (yesState (x:=0) (y:=1) (by norm_num)).1.smul hq,
    (yesState (x:=0) (y:=-1) (by norm_num)).1.smul hq,
    (yesState (x:=-1) (y:=0) (by norm_num)).1.smul hp, ?_⟩
  simp only [mixture]
  rw [add_assoc, add_comm _ (p • yes (-1) 0), ← add_assoc,
    add_right_comm _ _ (p • yes (-1) 0), add_assoc, ← smul_add, ← smul_add, hz, hx,
    ← add_smul, add_sub_cancel, one_smul]

theorem mixtureCoefficients (p : ℝ) :
    2*z (mixture p).first = p ∧ 2*t (mixture p).first = 1-p ∧
    2*z (mixture p).second = p ∧ 2*t (mixture p).second = -(1-p) := by
  have ha := yesMoments 1 0
  have hb := yesMoments 0 1
  have hc := yesMoments 0 (-1)
  simp only [Joint.first, Joint.second, mixture, z, t, bornAdd, bornSmul] at *
  obtain ⟨_,haz,hat⟩ := ha
  obtain ⟨_,hbz,hbt⟩ := hb
  obtain ⟨_,hcz,hct⟩ := hc
  simp only [div_left_inj' (by norm_num : (2:ℝ) ≠ 0)] at haz hat hbz hbt hcz hct
  simp [haz, hat, hbz, hbt, hcz, hct]
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem mixtureErrors {ρ : Qubit} (hρ : State ρ) (x y : ℝ) :
    born ρ (yes x y) - born ρ (mixture (weight x y)).first =
      (x+y-1)/2 * (z ρ + t ρ) ∧
    born ρ (yes x (-y)) - born ρ (mixture (weight x y)).second =
      (x+y-1)/2 * (z ρ - t ρ) := by
  simp only [mixture, weight, Joint.first, Joint.second, bornAdd, bornSmul, bornTarget hρ]
  constructor <;> ring

theorem thresholdEq (x y : ℝ) :
    threshold x y = (x+y-1)/2 * (Real.sqrt 2 * (1/2)) := by
  unfold threshold
  field_simp
  ring_nf
  norm_num
  ring

theorem mixtureUpper {x y : ℝ} (h : 1 ≤ x+y) :
    (mixture (weight x y)).Reads x y (threshold x y) := by
  have hd (ρ : Qubit) (hρ : State ρ) :
      |z ρ + t ρ| ≤ Real.sqrt 2 * (1/2) ∧ |z ρ - t ρ| ≤ Real.sqrt 2 * (1/2) := by
    have hh := effectDisk hρ.1
    rw [mass, hρ.2, Complex.one_re] at hh
    exact diagonalBound hh
  have hn : 0 ≤ (x+y-1)/2 := by linarith
  constructor
  · intro ρ hρ
    rw [(mixtureErrors hρ x y).1, abs_mul, abs_of_nonneg hn, thresholdEq]
    exact mul_le_mul_of_nonneg_left (hd ρ hρ).1 hn
  · intro ρ hρ
    rw [(mixtureErrors hρ x y).2, abs_mul, abs_of_nonneg hn, thresholdEq]
    exact mul_le_mul_of_nonneg_left (hd ρ hρ).2 hn

/-- Each marginal achieves its own worst-case error on a pure state. -/
theorem mixtureSharp (x y : ℝ) :
    ∃ ρ σ : Qubit, State ρ ∧ State σ ∧
      born ρ (yes x y) - born ρ (mixture (weight x y)).first = threshold x y ∧
      born σ (yes x (-y)) - born σ (mixture (weight x y)).second = threshold x y := by
  let s := Real.sqrt 2 / 2
  have hs : s^2+s^2 = 1 := by
    unfold s
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hρ := yesState hs
  have hσ := yesState (show s^2+(-s)^2 = 1 by simpa using hs)
  refine ⟨_,_,hρ,hσ, ?_, ?_⟩
  · rw [(mixtureErrors hρ x y).1, (yesMoments s s).2.1, (yesMoments s s).2.2, thresholdEq]
    unfold s
    ring
  · rw [(mixtureErrors hσ x y).2, (yesMoments s (-s)).2.1, (yesMoments s (-s)).2.2, thresholdEq]
    unfold s
    ring

theorem sharp {x y ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x^2+y^2 = 1) :
    (∃ G : Joint, G.Valid ∧ G.Reads x y ε) ↔ threshold x y ≤ ε := by
  constructor
  · rintro ⟨G,hG,h⟩
    exact exclusion hG h
  · intro he
    obtain ⟨ha,hb,hc⟩ := weightInterval hx hy hs
    have hu := mixtureUpper hc
    exact ⟨_, mixtureValid ha hb, fun ρ hρ ↦ (hu.1 ρ hρ).trans he,
      fun ρ hρ ↦ (hu.2 ρ hρ).trans he⟩

/-! ## Commuting readouts and joint measurements -/

open scoped MatrixOrder Matrix.Norms.L2Operator

/-- A positive unital additive compression already suffices. The two
physical effects are allowed to be unsharp and the physical algebra
need not be finite dimensional. -/
theorem compressed {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →+ Qubit) (hu : φ 1 = 1) (hp : ∀ a, 0 ≤ a → (φ a).PosSemidef)
    {R S : A} (hr : 0 ≤ R) (hr' : R ≤ 1) (hs : 0 ≤ S) (hs' : S ≤ 1)
    (hc : Commute R S) :
    ∃ G : Joint, G.Valid ∧ G.first = φ R ∧ G.second = φ S := by
  have hc' : Commute (1-R) S := (Commute.one_left _).sub_left hc
  have hpn := ((Commute.one_right _).sub_right hc).mul_nonneg hr (sub_nonneg.mpr hs')
  have hnp := hc'.mul_nonneg (sub_nonneg.mpr hr') hs
  have hnn := ((Commute.one_right _).sub_right hc').mul_nonneg (sub_nonneg.mpr hr')
    (sub_nonneg.mpr hs')
  refine ⟨⟨φ (R*S), φ (R*(1-S)), φ ((1-R)*S), φ ((1-R)*(1-S))⟩,
    ⟨hp _ (hc.mul_nonneg hr hs), hp _ hpn, hp _ hnp, hp _ hnn, ?_⟩, ?_, ?_⟩
  · simp only [← map_add]
    convert hu using 2
    noncomm_ring
  · simp only [Joint.first, ← map_add, ← mul_add, add_sub_cancel, mul_one]
  · simp only [Joint.second, ← map_add, ← add_mul, add_sub_cancel, one_mul]

theorem commutingExclusion {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →+ Qubit) (hu : φ 1 = 1) (hp : ∀ a, 0 ≤ a → (φ a).PosSemidef)
    {R S : A} (hr : 0 ≤ R) (hr' : R ≤ 1) (hs : 0 ≤ S) (hs' : S ≤ 1)
    (hc : Commute R S) {x y ε : ℝ} (ha : Uniform (φ R) x y ε) (hb : Uniform (φ S) x (-y) ε) :
    threshold x y ≤ ε := by
  obtain ⟨G,hG,hf,hg⟩ := compressed φ hu hp hr hr' hs hs' hc
  exact exclusion hG ⟨hf.symm ▸ ha, hg.symm ▸ hb⟩

abbrev Flags := Bool × Bool
abbrev Space := Flags × Fin 2
abbrev Encoding := Matrix Space (Fin 2) ℂ
abbrev Physical := Matrix Space Space ℂ

noncomputable def flag (f : Flags → Bool) : Physical :=
  Matrix.diagonal fun i ↦ if f i.1 then 1 else 0

theorem flagProjection (f : Flags → Bool) : IsStarProjection (flag f) := by
  constructor
  · show flag f * flag f = flag f
    rw [flag, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : f i.1 <;> simp [h]
  · show star (flag f) = flag f
    rw [flag, star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    by_cases h : f i.1 <;> simp [h]

theorem flagCommute (f g : Flags → Bool) : Commute (flag f) (flag g) := by
  show flag f * flag g = flag g * flag f
  simp only [flag, Matrix.diagonal_mul_diagonal, mul_comm]

noncomputable def stack (B : Flags → Qubit) : Encoding :=
  Matrix.of fun i j ↦ B i.1 i.2 j

theorem stackFormula (B : Flags → Qubit) (f : Flags → Bool) :
    (stack B)ᴴ * flag f * stack B =
      ∑ i : Flags, if f i then (B i)ᴴ * B i else 0 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [flag, Matrix.mul_diagonal]
  by_cases h : f k <;> simp [h, stack, Matrix.mul_apply]

noncomputable def branches (G : Joint) (i : Flags) : Qubit :=
  if i.1 then (if i.2 then G.pp else G.pn) else (if i.2 then G.np else G.nn)

theorem branchPositive {G : Joint} (h : G.Valid) (i : Flags) : 0 ≤ branches G i := by
  obtain ⟨hpp,hpn,hnp,hnn,_⟩ := h
  rcases i with ⟨_|_,_|_⟩
  · exact hnn.nonneg
  · exact hnp.nonneg
  · exact hpn.nonneg
  · exact hpp.nonneg

noncomputable def encode (G : Joint) : Encoding :=
  stack fun i ↦ CFC.sqrt (branches G i)

theorem encodedEvent {G : Joint} (h : G.Valid) (f : Flags → Bool) :
    (encode G)ᴴ * flag f * encode G =
      ∑ i : Flags, if f i then branches G i else 0 := by
  rw [encode, stackFormula]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← star_eq_conjTranspose, (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq,
    CFC.sqrt_mul_sqrt_self _ (branchPositive h i)]

/-- A concrete eight-dimensional dilation realizes both marginals
with commuting projections and a single isometry. -/
theorem dilation {G : Joint} (h : G.Valid) :
    (encode G)ᴴ * encode G = 1 ∧
    (encode G)ᴴ * flag Prod.fst * encode G = G.first ∧
    (encode G)ᴴ * flag Prod.snd * encode G = G.second := by
  have ht := encodedEvent h (fun _ ↦ true)
  have he : flag (fun _ ↦ true) = 1 := by simp [flag]
  rw [he, Matrix.mul_one] at ht
  have hs := h.2.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [ht]
    simpa [Fintype.sum_prod_type, Fintype.sum_bool, branches, add_assoc] using hs
  · rw [encodedEvent h]
    simp [Fintype.sum_prod_type, branches, Joint.first]
  · rw [encodedEvent h]
    simp [Fintype.sum_prod_type, branches, Joint.second]

noncomputable def compression (V : Encoding) : Physical →+ Qubit where
  toFun R := Vᴴ * R * V
  map_zero' := by simp
  map_add' R S := by simp [Matrix.mul_add, Matrix.add_mul]

theorem compressionPositive (V : Encoding) (R : Physical) (h : 0 ≤ R) :
    (compression V R).PosSemidef := h.posSemidef.conjTranspose_mul_mul_same V

theorem compressionUnital {V : Encoding} (h : Vᴴ * V = 1) : compression V 1 = 1 := by
  change Vᴴ * (1:Physical) * V = 1
  rwa [Matrix.mul_one]

/-- The same threshold is necessary and sufficient for commuting
physical effects. Eight dimensions suffice for the physical space. -/
theorem sharpCommuting {x y ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x^2+y^2 = 1) :
    (∃ (V : Encoding) (R S : Physical), Vᴴ * V = 1 ∧
      0 ≤ R ∧ R ≤ 1 ∧ 0 ≤ S ∧ S ≤ 1 ∧ Commute R S ∧
      Uniform (compression V R) x y ε ∧ Uniform (compression V S) x (-y) ε) ↔
      threshold x y ≤ ε := by
  constructor
  · rintro ⟨V,R,S,hV,hR,hR',hS,hS',hc,ha,hb⟩
    exact commutingExclusion (compression V) (compressionUnital hV) (compressionPositive V)
      hR hR' hS hS' hc ha hb
  · intro he
    obtain ⟨G,hG,hr⟩ := (sharp hx hy hs).mpr he
    obtain ⟨hv,hf,hs'⟩ := dilation hG
    have ha := flagProjection Prod.fst
    have hb := flagProjection Prod.snd
    refine ⟨_,_,_,hv,ha.nonneg,ha.le_one,hb.nonneg,hb.le_one,flagCommute _ _,?_,?_⟩
    · change Uniform ((encode G)ᴴ * flag Prod.fst * encode G) x y ε
      rw [hf]
      exact hr.1
    · change Uniform ((encode G)ᴴ * flag Prod.snd * encode G) x (-y) ε
      rw [hs']
      exact hr.2

/-! ## The commutator parameter and the peak -/

theorem targetOverlap {x y : ℝ} (hs : x^2+y^2 = 1) :
    born (yes x y) (yes x (-y)) = x^2 := by
  obtain ⟨hm,hz,ht⟩ := yesMoments x (-y)
  rw [bornYes, hm, hz, ht]
  linarith only [hs]

noncomputable def distance (x y : ℝ) : ℝ :=
  ‖yes x y * yes x (-y) - yes x (-y) * yes x y‖

theorem commutator (x y : ℝ) :
    yes x y * yes x (-y) - yes x (-y) * yes x y = (x*y) • (X*Z) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num [yes, observable, X, Z, Complex.real_smul] <;> ring

theorem distanceEq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : distance x y = x*y := by
  obtain ⟨hz,hx',hzz,hxx,_⟩ := pauli
  have hu : X*Z ∈ unitary Qubit := by
    refine Submonoid.mul_mem _ ?_ ?_ <;> simp only [Unitary.mem_iff, hx', hz, hxx, hzz, and_self]
  rw [distance, commutator, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx hy),
    CStarRing.norm_of_mem_unitary hu, mul_one]

noncomputable def floorError (d : ℝ) := (Real.sqrt (1+2*d)-1)/(2*Real.sqrt 2)

theorem thresholdDistance {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x^2+y^2 = 1) :
    threshold x y = floorError (distance x y) := by
  have he : 1+2*(x*y) = (x+y)^2 := by linarith only [hs]
  rw [floorError, distanceEq hx hy, he, Real.sqrt_sq (add_nonneg hx hy), threshold]

theorem sharpDistance {x y ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x^2+y^2 = 1) :
    (∃ G : Joint, G.Valid ∧ G.Reads x y ε) ↔ floorError (distance x y) ≤ ε := by
  rw [sharp hx hy hs, thresholdDistance hx hy hs]

theorem peakValue : floorError (1/2) = (2-Real.sqrt 2)/4 := by
  unfold floorError
  rw [show (1:ℝ)+2*(1/2) = 2 by norm_num]
  field_simp
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem peakLower : (0.1464:ℝ) < floorError (1/2) := by
  have h : Real.sqrt 2 < 884/625 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  rw [peakValue]
  linarith only [h]

theorem peakUpper {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x^2+y^2 = 1) :
    threshold x y ≤ (2-Real.sqrt 2)/4 := by
  rw [← peakValue, thresholdDistance hx hy hs, distanceEq hx hy]
  have hb : 1+2*(x*y) ≤ 1+2*(1/2) := by linarith only [hs,sq_nonneg (x-y)]
  exact div_le_div_of_nonneg_right
    (sub_le_sub (Real.sqrt_le_sqrt hb) le_rfl) (by positivity)

theorem peakAttained :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x^2+y^2 = 1 ∧ distance x y = 1/2 ∧
      threshold x y = (2-Real.sqrt 2)/4 := by
  let s := Real.sqrt 2 / 2
  have hn : 0 ≤ s := by unfold s; positivity
  have he : s^2 = 1/2 := by
    unfold s
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hs : s^2+s^2 = 1 := by rw [he]; norm_num
  have hd : distance s s = 1/2 := by rw [distanceEq hn hn, ← sq, he]
  exact ⟨s,s,hn,hn,hs,hd,by rw [thresholdDistance hn hn hs, hd, peakValue]⟩

/-! ## Supremum over two-dimensional blocks -/

theorem floorMonotone : Monotone floorError := by
  intro u v huv
  exact div_le_div_of_nonneg_right
    (sub_le_sub (Real.sqrt_le_sqrt (by linarith only [huv] : 1+2*u ≤ 1+2*v)) le_rfl)
    (by positivity)

theorem floorContinuous : Continuous floorError :=
  ((Real.continuous_sqrt.comp (continuous_const.add
    (continuous_const.mul continuous_id))).sub continuous_const).div_const _

/-- A common probability tolerance for any nonempty family of qubit
blocks is governed by the supremum of their commutator norms. -/
theorem familySharp {ι : Type*} [Nonempty ι] {x y : ι → ℝ} {ε : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hs : ∀ i, (x i)^2 + (y i)^2 = 1) :
    (∀ i, ∃ G : Joint, G.Valid ∧ G.Reads (x i) (y i) ε) ↔
      floorError (⨆ i, x i * y i) ≤ ε := by
  have hb : BddAbove (Set.range fun i ↦ x i * y i) := by
    refine ⟨1/2, Set.forall_mem_range.mpr fun i ↦ ?_⟩
    linarith only [hs i,sq_nonneg (x i-y i)]
  constructor
  · intro h
    rw [floorMonotone.map_ciSup_of_continuousAt floorContinuous.continuousAt hb]
    apply ciSup_le
    intro i
    rw [← distanceEq (hx i) (hy i), ← sharpDistance (hx i) (hy i) (hs i)]
    exact h i
  · intro h i
    rw [sharpDistance (hx i) (hy i) (hs i), distanceEq (hx i) (hy i)]
    exact (floorMonotone (le_ciSup hb i)).trans h

theorem oscillatorThreshold {c ε : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    (∀ j : ℕ, ∃ G : Joint, G.Valid ∧ G.Reads (c^j) (Real.sqrt (1-c^(2*j))) ε) ↔
      floorError (⨆ j : ℕ, c^j * Real.sqrt (1-c^(2*j))) ≤ ε := by
  refine familySharp (x:=fun j ↦ c^j) (y:=fun j ↦ Real.sqrt (1-c^(2*j)))
    (fun j ↦ pow_nonneg hc j) (fun _ ↦ Real.sqrt_nonneg _) (fun j ↦ ?_)
  rw [Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ hc hc')), ← pow_mul, Nat.mul_comm j 2,
    add_sub_cancel]

theorem peakLimit {ι : Type*} {l : Filter ι} {d : ι → ℝ}
    (h : Filter.Tendsto d l (nhds (1/2))) :
    Filter.Tendsto (fun i ↦ floorError (d i)) l (nhds ((2-Real.sqrt 2)/4)) := by
  rw [← peakValue]
  exact (floorContinuous.tendsto _).comp h

end AreaAlgebra.JointReadout
