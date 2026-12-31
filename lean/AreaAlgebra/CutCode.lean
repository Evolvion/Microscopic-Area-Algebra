import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Register code and distances across cuts

The matrix construction uses a fixed attachment of two three-level
registers. Both lifts are verified on the code itself. The right lift
takes two sector coefficients commuting with the control projection.

The C*-algebra calculation is independent of the registers. For the
oscillator application, the input to `modeDistance` consists of two
number bases, the two vacuum projections and the overlap amplitudes
between the selected basis vectors. The Fock-space realization and
the geometric dependence of the overlap are external to this file.
-/

open Filter Topology
open scoped Matrix ComplexConjugate

namespace AreaAlgebra.CutCode

/-! ## The exact distance to a projection commutant -/

section

variable {A : Type*} [Ring A] [StarRing A] {P : A}

/-- Retain just the two diagonal corners. -/
def pinch (P X : A) : A := (1-P)*X*(1-P) + P*X*P

theorem pinchCommutes (hp : IsStarProjection P) (X : A) : Commute P (pinch P X) := by
  show P * pinch P X = pinch P X * P
  simp only [pinch, mul_add, add_mul, ← mul_assoc, hp.mul_one_sub_self, hp.isIdempotentElem.eq,
    zero_mul, zero_add]
  simp only [mul_assoc, hp.one_sub_mul_self, hp.isIdempotentElem.eq, mul_zero, zero_add]

theorem pinchFixes (hp : IsStarProjection P) {X : A} (h : Commute P X) : pinch P X = X := by
  have h' : (1-P)*X = X*(1-P) := by rw [sub_mul, one_mul, mul_sub, mul_one, h.eq]
  rw [pinch, h', h.eq, mul_assoc, mul_assoc X, hp.one_sub.isIdempotentElem.eq,
    hp.isIdempotentElem.eq, ← mul_add, sub_add_cancel, mul_one]

end

section

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A] {P : A}

/-- Multiplication by the reflection 2P−1 preserves the norm. -/
theorem pinchDistance (hp : IsStarProjection P) (X : A) :
    ‖X - pinch P X‖ = ‖P*X-X*P‖ := by
  have hi : X - pinch P X = (2*P-1)*(P*X-X*P) := by
    have hh : P*(P*X) = P*X := by rw [← mul_assoc, hp.isIdempotentElem.eq]
    unfold pinch
    noncomm_ring [hh]
  rw [hi, CStarRing.norm_mem_unitary_mul _ hp.two_mul_sub_one_mem_unitary]

variable [NormedAlgebra ℂ A]

/-- Comparison with an arbitrary commuting approximant. -/
theorem commutatorBound (hp : IsStarProjection P) (X Y : A) (hy : Commute P Y) :
    ‖P*X-X*P‖ ≤ ‖X-Y‖ := by
  have he : (2:ℂ) • (P*X-X*P) = (2*P-1)*(X-Y) - (X-Y)*(2*P-1) := by
    rw [two_smul]
    noncomm_ring [hy.eq]
  have h := norm_sub_le ((2*P-1)*(X-Y)) ((X-Y)*(2*P-1))
  rw [← he, norm_smul, Complex.norm_ofNat,
    CStarRing.norm_mem_unitary_mul _ hp.two_mul_sub_one_mem_unitary,
    CStarRing.norm_mul_mem_unitary _ hp.two_mul_sub_one_mem_unitary] at h
  linarith only [h]

theorem lowerDistance (hp : IsStarProjection P) (X : A) {M : Set A}
    (hne : M.Nonempty) (hm : ∀ Y ∈ M, Commute P Y) :
    ‖P*X-X*P‖ ≤ Metric.infDist X M := by
  refine (Metric.le_infDist hne).mpr fun Y hY ↦ ?_
  rw [dist_eq_norm]
  exact commutatorBound hp X Y (hm Y hY)

/-- Pinching realizes the infimum in the full commutant. The same
formula holds for any comparison set containing the pinched element. -/
theorem exactDistance (hp : IsStarProjection P) (X : A) {M : Set A}
    (hm : ∀ Y ∈ M, Commute P Y) (hin : pinch P X ∈ M) :
    Metric.infDist X M = ‖P*X-X*P‖ := by
  apply le_antisymm _ (lowerDistance hp X ⟨_,hin⟩ hm)
  calc
    _ ≤ dist X (pinch P X) := Metric.infDist_le_dist_of_mem hin
    _ = _ := by rw [dist_eq_norm, pinchDistance hp X]

theorem commutantDistance (hp : IsStarProjection P) (X : A) :
    Metric.infDist X {Y : A | Commute P Y} = ‖P*X-X*P‖ :=
  exactDistance hp X (fun _ hy ↦ hy) (pinchCommutes hp X)

/-- The midpoint of the two eigenvalues is always an available
approximant in a unital comparison algebra. -/
theorem halfDistance {Q : A} (hq : IsStarProjection Q) {M : Set A}
    (half : (1/2:ℂ) • (1:A) ∈ M) : Metric.infDist Q M ≤ 1/2 := by
  refine (Metric.infDist_le_dist_of_mem half).trans ?_
  rw [dist_eq_norm]
  have hi : (2:ℂ) • (Q-(1/2:ℂ) • (1:A)) = 2*Q-1 := by
    rw [smul_sub, smul_smul, show (2:ℂ)*(1/2) = 1 by norm_num, one_smul,
      two_smul, two_mul]
  nontriviality A
  have hu := CStarRing.norm_of_mem_unitary hq.two_mul_sub_one_mem_unitary
  rw [← hi, norm_smul, Complex.norm_ofNat] at hu
  linarith only [hu]

end

/-- Distances to a unital linear space are unchanged on passing to
the complementary projection. Only closure under Y ↦ 1−Y is used. -/
theorem complementDistance {A : Type*} [NormedRing A] {M : Set A}
    (hne : M.Nonempty) (hm : ∀ Y ∈ M, 1-Y ∈ M) (X : A) :
    Metric.infDist (1-X) M = Metric.infDist X M := by
  have he (Y Z : A) : dist (1-Y) (1-Z) = dist Y Z := by
    rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
  have hl (Y : A) : Metric.infDist (1-Y) M ≤ Metric.infDist Y M := by
    refine (Metric.le_infDist hne).mpr fun Z hz ↦ ?_
    rw [← he Y Z]
    exact Metric.infDist_le_dist_of_mem (hm Z hz)
  exact le_antisymm (hl X) (by simpa using hl (1-X))

/-- The two off-diagonal corners of a projection have the same norm.
The square of the exact distance can therefore be computed on just
the P corner. -/
theorem distanceSquared {A : Type*} [CStarAlgebra A] {P Q : A}
    (hp : IsStarProjection P) (hq : IsStarProjection Q) {M : Set A}
    (hm : ∀ Y ∈ M, Commute P Y) (hin : pinch P Q ∈ M) :
    (Metric.infDist Q M)^2 = ‖P*Q*P - (P*Q*P)^2‖ := by
  let T := (1-P)*Q*P
  have ht : star T = P*Q*(1-P) := by
    simp [T, star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq, mul_assoc]
  have hnil : T*T = 0 := by
    unfold T
    rw [mul_assoc, ← mul_assoc P, ← mul_assoc P, hp.mul_one_sub_self, zero_mul,
      zero_mul, mul_zero]
  have hnil' : star T * star T = 0 := by rw [← star_mul, hnil, star_zero]
  have hperp : star T * T * (T * star T) = 0 := by
    rw [mul_assoc, ← mul_assoc T, hnil, zero_mul, mul_zero]
  have hc : P*Q-Q*P = star T-T := by
    rw [ht]
    unfold T
    noncomm_ring
  have hs : star (star T-T) * (star T-T) = star T*T + T*star T := by
    rw [star_sub, star_star, sub_mul, mul_sub, mul_sub, hnil, hnil']
    abel
  have ha : star T*T = P*Q*P - (P*Q*P)^2 := by
    rw [ht]
    unfold T
    rw [mul_assoc, ← mul_assoc (1-P), ← mul_assoc (1-P), hp.one_sub.isIdempotentElem.eq,
      sub_mul, sub_mul, one_mul, mul_sub, sq]
    simp only [mul_assoc, ← mul_assoc Q Q, hq.isIdempotentElem.eq,
      ← mul_assoc P P, hp.isIdempotentElem.eq]
  rw [exactDistance hp Q hm hin, hc, sq, ← CStarRing.norm_star_mul_self, hs,
    (IsSelfAdjoint.star_mul_self T).norm_add_eq_max (IsSelfAdjoint.mul_star_self T) hperp,
    ← ha, CStarRing.norm_star_mul_self, CStarRing.norm_self_mul_star, max_self]

/-! ## Detecting the distance with a single eigenvector -/

section

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {P Q : K →L[ℂ] K}

/-- The compression eigenvalue determines the full norm of the
commutator on the corresponding unit vector. -/
theorem eigenvector (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (ξ : K) (z : ℝ) (hξ : ‖ξ‖ = 1) (hfix : P ξ = ξ)
    (hz : (P*Q*P) ξ = (z:ℂ) • ξ) :
    ‖(P*Q-Q*P) ξ‖^2 = z-z^2 := by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hfix] at hz
  have he : inner ℂ ξ (Q ξ) = z := by
    calc
      _ = inner ℂ (P ξ) (Q ξ) := by rw [hfix]
      _ = inner ℂ ξ (P (Q ξ)) := by
        rw [← P.adjoint_inner_right, hp.isSelfAdjoint.adjoint_eq]
      _ = _ := by rw [hz, inner_smul_right, inner_self_eq_norm_sq_to_K, hξ]; simp
  have hn : ‖Q ξ‖^2 = z := by
    have hh : Q (Q ξ) = Q ξ := congrArg (fun T : K →L[ℂ] K ↦ T ξ) hq.isIdempotentElem.eq
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, ← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K,
      ← Q.adjoint_inner_right, hq.isSelfAdjoint.adjoint_eq, hh, he, RCLike.ofReal_eq_complex_ofReal]
  rw [sub_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, hfix, hz, norm_sub_sq (𝕜 := ℂ), norm_smul,
    Complex.norm_real, Real.norm_eq_abs, hξ, mul_one, sq_abs, hn, inner_smul_left, he,
    RCLike.re_to_complex]
  simp
  ring

/-- A unit eigenvector of PQP gives a lower bound for distance to
any commuting comparison space, even if it is smaller than the full
commutant. -/
theorem eigenDistance (hp : IsStarProjection P) (hq : IsStarProjection Q)
    {M : Set (K →L[ℂ] K)} (hne : M.Nonempty) (hm : ∀ Y ∈ M, Commute P Y)
    (ξ : K) (z : ℝ) (hξ : ‖ξ‖ = 1) (hfix : P ξ = ξ)
    (hz : (P*Q*P) ξ = (z:ℂ) • ξ) :
    z-z^2 ≤ (Metric.infDist Q M)^2 := by
  have h := (P*Q-Q*P).le_opNorm ξ
  rw [hξ, mul_one] at h
  rw [← eigenvector hp hq ξ z hξ hfix hz]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.trans (lowerDistance hp Q hne hm)) 2

/-- An eigenvalue exactly at the midpoint saturates the distance. -/
theorem exactHalf (hp : IsStarProjection P) (hq : IsStarProjection Q)
    {M : Set (K →L[ℂ] K)} (half : (1/2:ℂ) • (1 : K →L[ℂ] K) ∈ M)
    (hm : ∀ Y ∈ M, Commute P Y)
    (ξ : K) (hξ : ‖ξ‖ = 1) (hfix : P ξ = ξ)
    (hz : (P*Q*P) ξ = (1/2:ℂ) • ξ) :
    Metric.infDist Q M = 1/2 := by
  have hb := eigenDistance hp hq ⟨_,half⟩ hm ξ (1/2) hξ hfix (by simpa using hz)
  exact le_antisymm (halfDistance hq half)
    (le_of_sq_le_sq (by linarith only [hb]) Metric.infDist_nonneg)

/-- The gap for the entire inner unit ball is maximal whenever inner
unitaries can move one outer-sector unit vector arbitrarily close
to the opposite sector. -/
theorem unitBallGap (hp : IsStarProjection P) {L M : Set (K →L[ℂ] K)}
    (hl : 0 ∈ L) (hm : 0 ∈ M) (hc : ∀ Y ∈ M, Commute P Y)
    (ξ : K) (hξ : ‖ξ‖ = 1) (hfix : P ξ = ξ)
    (hw : ∀ ε : ℝ, 0 < ε → ∃ U ∈ L, U ∈ unitary (K →L[ℂ] K) ∧ ‖P (U ξ)‖ < ε) :
    sSup {d : ℝ | ∃ X ∈ L, ‖X‖ ≤ 1 ∧ Metric.infDist X M = d} = 1 := by
  let D := {d : ℝ | ∃ X ∈ L, ‖X‖ ≤ 1 ∧ Metric.infDist X M = d}
  have hub : 1 ∈ upperBounds D := by
    rintro _ ⟨X, _, hx, rfl⟩
    exact (Metric.infDist_le_dist_of_mem hm).trans (by simpa using hx)
  have hne : D.Nonempty := ⟨_, 0, hl, by simp, rfl⟩
  refine le_antisymm (csSup_le hne hub) (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  obtain ⟨U,hu,hunit,hsmall⟩ := hw ε hε
  have : Nontrivial K := nontrivial_of_ne ξ 0 (by
    intro he
    rw [he, norm_zero] at hξ
    exact zero_ne_one hξ)
  have hmem : Metric.infDist U M ∈ D :=
    ⟨U, hu, (CStarRing.norm_of_mem_unitary hunit).le, rfl⟩
  have h := (P*U-U*P).le_opNorm ξ
  rw [hξ, mul_one, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hfix, norm_sub_rev] at h
  have hv := norm_sub_norm_le (U ξ) (P (U ξ))
  rw [ContinuousLinearMap.norm_map_of_mem_unitary hunit, hξ] at hv
  have hd := (hv.trans h).trans ((lowerDistance hp U ⟨_,hm⟩ hc).trans
    (le_csSup ⟨_,hub⟩ hmem))
  change 1 < sSup D + ε
  linarith only [hd,hsmall]

/-- Parseval gives an operator norm upper bound even if the
eigenbasis has arbitrary multiplicity. -/
theorem basisNorm {ι : Type*} (b : HilbertBasis ι ℂ K) {T : K →L[ℂ] K}
    (ht : IsSelfAdjoint T) {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, ∃ z : ℂ,
      T (b i) = z • b i ∧ ‖z‖ ≤ r) : ‖T‖ ≤ r := by
  have parseval (x : K) : HasSum (fun i ↦ ‖inner ℂ (b i) x‖^2) (‖x‖^2) := by
    have hs := (b.hasSum_inner_mul_inner x x).mapL Complex.reCLM
    have hprod (i : ι) : inner ℂ x (b i) * inner ℂ (b i) x = ↑(‖inner ℂ (b i) x‖^2) := by
      rw [← inner_conj_symm, Complex.conj_mul', Complex.ofReal_pow]
    simp only [Complex.reCLM_apply, hprod,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re] at hs
    exact hs
  refine T.opNorm_le_bound hr fun x ↦ le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  refine hasSum_le (fun i ↦ ?_) (parseval (T x)) ((parseval x).mul_left (r^2))
  obtain ⟨z, hz, hz'⟩ := h i
  rw [← T.adjoint_inner_left, ht.adjoint_eq, hz, inner_smul_left, norm_mul,
    Complex.norm_conj, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz' 2) (sq_nonneg _)

theorem overlapSquare {c : ℝ} (hc : 0 < c) (hc' : c < 1) (j : ℕ) :
    (c^j * Real.sqrt (1-c^(2*j)))^2 = c^(2*j) - (c^(2*j))^2 := by
  have h : c^(2*j) ≤ 1 := pow_le_one₀ hc.le hc'.le
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr h), ← pow_mul, Nat.mul_comm j 2]
  ring

/-- Exact distance when the compression has the complete geometric
spectrum, allowing a kernel and arbitrary degeneracies. -/
theorem exactOverlapDistance (hp : IsStarProjection P) (hq : IsStarProjection Q)
    {M : Set (K →L[ℂ] K)} (hm : ∀ Y ∈ M, Commute P Y) (hin : pinch P Q ∈ M)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1) {ι : Type*} (b : HilbertBasis ι ℂ K)
    (hgrid : ∀ i, (P*Q*P) (b i) = 0 ∨
      ∃ j : ℕ, (P*Q*P) (b i) = ((c^(2*j):ℝ):ℂ) • b i)
    (hall : ∀ j : ℕ, ∃ i, (P*Q*P) (b i) = ((c^(2*j):ℝ):ℂ) • b i) :
    Metric.infDist Q M = ⨆ j : ℕ, c^j * Real.sqrt (1-c^(2*j)) := by
  let T := P*Q*P
  let f (j : ℕ) := c^j * Real.sqrt (1-c^(2*j))
  have hs : IsSelfAdjoint T := by
    show star (P*Q*P) = P*Q*P
    simp [hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq, mul_assoc]
  have hs' : IsSelfAdjoint (T-T^2) := hs.sub (hs.pow 2)
  have he (j : ℕ) (i : ι) (h : T (b i) = ((c^(2*j):ℝ):ℂ) • b i) :
      (T-T^2) (b i) = ((f j ^ 2:ℝ):ℂ) • b i := by
    rw [sub_apply, sq, mul_apply_eq_comp T T, h, map_smul, h, smul_smul, ← sub_smul]
    unfold f
    rw [overlapSquare hc hc', Complex.ofReal_sub, Complex.ofReal_pow _ 2, sq]
  have hd : (Metric.infDist Q M)^2 = ‖T-T^2‖ := distanceSquared hp hq hm hin
  have hlo (j : ℕ) : f j ≤ Metric.infDist Q M := by
    obtain ⟨i, hi⟩ := hall j
    apply le_of_sq_le_sq _ Metric.infDist_nonneg
    rw [hd]
    have hn := (T-T^2).le_opNorm (b i)
    rw [he j i hi, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      b.orthonormal.norm_eq_one i, mul_one, mul_one] at hn
    exact hn
  have hbd : BddAbove (Set.range f) := ⟨_, Set.forall_mem_range.mpr hlo⟩
  have hn : 0 ≤ iSup f := (show 0 ≤ f 0 by unfold f; positivity).trans (le_ciSup hbd 0)
  refine le_antisymm (le_of_sq_le_sq ?_ hn) (ciSup_le hlo)
  rw [hd]
  refine basisNorm b hs' (sq_nonneg _) fun i ↦ ?_
  rcases hgrid i with hi | ⟨j,hj⟩
  · have h0 : T (b i) = 0 := hi
    exact ⟨0, by rw [sub_apply, sq, mul_apply_eq_comp T T, h0, map_zero, sub_zero, zero_smul],
      by rw [norm_zero]; exact sq_nonneg _⟩
  · refine ⟨_, he j i hj, ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (by unfold f; positivity) (le_ciSup hbd j) 2

/-- Determine a projection of x from its coefficients on the selected
part of a Hilbert basis. No restrictions are needed on the remaining
coefficients of x. -/
theorem projectBasis (hp : IsStarProjection P) {ι : Type*} [DecidableEq ι]
    (b : HilbertBasis ι ℂ K) {S : Set ι} [DecidablePred (· ∈ S)]
    (hb : ∀ i, P (b i) = if i ∈ S then b i else 0)
    {i : ι} (hi : i ∈ S) (x : K) (z : ℂ)
    (hx : ∀ k ∈ S, inner ℂ (b k) x = if k=i then z else 0) :
    P x = z • b i := by
  apply b.repr.injective
  apply lp.ext
  funext k
  rw [b.repr_apply_apply, b.repr_apply_apply, ← P.adjoint_inner_left,
    hp.isSelfAdjoint.adjoint_eq, hb, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
  by_cases hk : k ∈ S
  · rw [ite_eq_left hk, hx k hk]
    by_cases h : k=i <;> simp [h]
  · have hn : k ≠ i := fun h ↦ hk (h.symm ▸ hi)
    simp [hk, hn]

/-- Number-state overlap data alone suffice. Here S labels the
vacuum in the distinguished mode, and n is the occupation of the
other mode. The two bases may also carry spectator indices. -/
theorem modeDistance (hp : IsStarProjection P) (hq : IsStarProjection Q)
    {M : Set (K →L[ℂ] K)} (hm : ∀ Y ∈ M, Commute P Y) (hin : pinch P Q ∈ M)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1) {ι : Type*} [DecidableEq ι]
    (b d : HilbertBasis ι ℂ K) {S : Set ι} [DecidablePred (· ∈ S)]
    (hb : ∀ i, P (b i) = if i ∈ S then b i else 0)
    (hd : ∀ i, Q (d i) = if i ∈ S then d i else 0)
    (n : ι → ℕ) (hall : ∀ j : ℕ, ∃ i ∈ S, n i = j)
    (hov : ∀ i ∈ S, ∀ k ∈ S, inner ℂ (b i) (d k) =
      if i=k then ((c^(n i):ℝ):ℂ) else 0) :
    Metric.infDist Q M = ⨆ j : ℕ, c^j * Real.sqrt (1-c^(2*j)) := by
  have he (i : ι) (hi : i ∈ S) : (P*Q*P) (b i) = ((c^(2*n i):ℝ):ℂ) • b i := by
    have hu : P (d i) = ((c^(n i):ℝ):ℂ) • b i := by
      refine projectBasis hp b hb hi _ _ fun k hk ↦ ?_
      rw [hov k hk i hi]
      by_cases h : k=i <;> simp [h]
    have hv : Q (b i) = ((c^(n i):ℝ):ℂ) • d i := by
      refine projectBasis hq d hd hi _ _ fun k hk ↦ ?_
      rw [← inner_conj_symm, hov i hi k hk]
      by_cases h : i=k
      · subst k
        simp
      · simp [h, Ne.symm h]
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hb, ite_eq_left hi, hv, map_smul, hu,
      smul_smul, ← Complex.ofReal_mul, ← pow_add, two_mul]
  refine exactOverlapDistance hp hq hm hin hc hc' b (fun i ↦ ?_) (fun j ↦ ?_)
  · by_cases hi : i ∈ S
    · exact Or.inr ⟨n i, he i hi⟩
    · exact Or.inl (by rw [mul_apply_eq_comp, hb, ite_eq_right hi, map_zero])
  · obtain ⟨i,hi,rfl⟩ := hall j
    exact ⟨i, he i hi⟩

/-- Round on the geometric grid by crossing 1/(1+c²). This yields an
explicit lower bound without requiring a grid point exactly at 1/2. -/
theorem geometricGrid {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∃ j : ℕ, (c/(1+c^2))^2 ≤ c^(2*j) - (c^(2*j))^2 := by
  have hd : 0 < 1+c^2 := by positivity
  have hex : ∃ k : ℕ, (c^2)^k ≤ 1/(1+c^2) := by
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < 1/(1+c^2) by positivity)
      (pow_lt_one₀ hc.le hc' (by decide : 2 ≠ (0:ℕ)))
    exact ⟨k, hk.le⟩
  let j := Nat.find hex
  have hhi : (c^2)^j ≤ 1/(1+c^2) := Nat.find_spec hex
  have hj : 0 < j := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero] at hhi
    exact (not_le.mpr ((div_lt_iff₀ hd).mpr (by nlinarith))) hhi
  have hprev : 1/(1+c^2) < (c^2)^(j-1) :=
    lt_of_not_ge (Nat.find_min hex (m:=j-1) (Nat.sub_lt hj Nat.one_pos))
  have hlo : c^2/(1+c^2) ≤ (c^2)^j := by
    calc
      _ = 1/(1+c^2) * c^2 := by ring
      _ ≤ (c^2)^(j-1) * c^2 := mul_le_mul_of_nonneg_right hprev.le (sq_nonneg c)
      _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hj]
  refine ⟨j, ?_⟩
  rw [pow_mul]
  have hi : (c^2)^j - ((c^2)^j)^2 - (c/(1+c^2))^2 =
      ((c^2)^j-c^2/(1+c^2)) * (1/(1+c^2)-(c^2)^j) := by
    field_simp
    ring
  exact sub_nonneg.mp (hi.symm ▸ mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi))

theorem overlapDistance (hp : IsStarProjection P) (hq : IsStarProjection Q)
    {M : Set (K →L[ℂ] K)} (half : (1/2:ℂ) • (1 : K →L[ℂ] K) ∈ M)
    (hm : ∀ Y ∈ M, Commute P Y) {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    (he : ∀ j : ℕ, ∃ ξ : K, ‖ξ‖ = 1 ∧ P ξ = ξ ∧
      (P*Q*P) ξ = ((c^(2*j):ℝ):ℂ) • ξ) :
    c/(1+c^2) ≤ Metric.infDist Q M ∧ Metric.infDist Q M ≤ 1/2 := by
  obtain ⟨j, hj⟩ := geometricGrid hc hc'
  obtain ⟨ξ, hu, hf, hz⟩ := he j
  have hb := eigenDistance hp hq ⟨_,half⟩ hm ξ (c^(2*j)) hu hf hz
  exact ⟨le_of_sq_le_sq (hj.trans hb) Metric.infDist_nonneg, halfDistance hq half⟩

/-- The distance tends to 1/2 for overlaps approaching one through
the open interval. The unit eigenvectors may depend on both indices. -/
theorem distanceLimit (hp : IsStarProjection P)
    {M : Set (K →L[ℂ] K)} (half : (1/2:ℂ) • (1 : K →L[ℂ] K) ∈ M)
    (hm : ∀ Y ∈ M, Commute P Y)
    {ι : Type*} {l : Filter ι} {c : ι → ℝ} {R : ι → K →L[ℂ] K}
    (hc : Tendsto c l (𝓝 1)) (h : ∀ᶠ i in l,
      0 < c i ∧ c i < 1 ∧ IsStarProjection (R i) ∧
      ∀ j : ℕ, ∃ ξ : K, ‖ξ‖ = 1 ∧ P ξ = ξ ∧
        (P*R i*P) ξ = (((c i)^(2*j):ℝ):ℂ) • ξ) :
    Tendsto (fun i ↦ Metric.infDist (R i) M) l (𝓝 (1/2)) := by
  have hb := h.mono (fun _ hi ↦
    overlapDistance hp hi.2.2.1 half hm hi.1 hi.2.1 hi.2.2.2)
  have hlo : Tendsto (fun i ↦ c i/(1+(c i)^2)) l (𝓝 (1/2)) := by
    simpa only [Pi.div_def, one_pow, one_add_one_eq_two] using
      hc.div ((hc.pow 2).const_add 1) (by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    (hb.mono fun _ hi ↦ hi.1) (hb.mono fun _ hi ↦ hi.2)

end

/-! ## A pair of three-level registers and a controlled reflection -/

abbrev Labels := Fin 3 × Fin 3

def idle : Labels := (0,0)

noncomputable def amp : ℂ := ↑(Real.sqrt (1/2))

theorem ampReal : conj amp = amp := by simp [amp]

theorem ampSquare : amp * amp = 1/2 := by
  rw [amp, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

def base (z : Labels) : ℂ := if z = idle then 1 else 0

noncomputable def bell (z : Labels) : ℂ := if z.1 = z.2 ∧ z.1 ≠ 0 then amp else 0

noncomputable def delta (z : Labels) : ℂ := base z - bell z

theorem deltaNorm : ∑ z : Labels, star (delta z) * delta z = 2 := by
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, delta, base, bell, idle,
    ampReal, ampSquare]

section

variable {A : Type*} [Ring A] [Algebra ℂ A] {P : A}

noncomputable def reflector (P : A) : Matrix Labels Labels A :=
  Matrix.of fun i j ↦ (delta i * star (delta j)) • P

/-- The Householder reflection taking the idle vector to the Bell
vector acts in the P sector only. -/
noncomputable def control (P : A) : Matrix Labels Labels A := 1 - reflector P

noncomputable def sector (P : A) (i : Fin 3) : A := if i=0 then (1-P) else amp • P

theorem firstColumn (P : A) (i j : Fin 3) :
    control P (i,j) idle = if i=j then sector P i else 0 := by
  by_cases h : i = j
  · subst j
    by_cases hi : i = 0
    · subst i
      simp [control, reflector, delta, base, bell, sector, idle]
    · simp [control, reflector, delta, base, bell, sector, idle, hi]
  · have hn : ¬ (i = 0 ∧ j = 0) := fun h₀ ↦ h (h₀.1.trans h₀.2.symm)
    simp [control, reflector, delta, base, bell, idle, h, hn]

/-- Control produces exactly the two register vectors used in the
conditional entropy calculation. -/
theorem controlledState (P : A) (z : Labels) :
    control P z idle = base z • (1-P) + bell z • P := by
  rcases z with ⟨i,j⟩
  rw [firstColumn]
  by_cases h : i = j
  · subst j
    by_cases hi : i = 0 <;> simp [base, bell, sector, idle, hi]
  · have hn : ¬ (i = 0 ∧ j = 0) := fun h₀ ↦ h (h₀.1.trans h₀.2.symm)
    simp [base, bell, idle, h, hn]

variable [StarRing A]

theorem reflectorSquare (hp : IsStarProjection P) :
    reflector P * reflector P = reflector P + reflector P := by
  ext i j
  rw [Matrix.mul_apply, Matrix.add_apply]
  simp only [reflector, Matrix.of_apply]
  calc
    _ = ∑ k : Labels, ((star (delta k)*delta k)*(delta i * star (delta j))) • P := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_mul_assoc, mul_smul_comm, hp.isIdempotentElem.eq, smul_smul]
      congr 1
      ring
    _ = _ := by
      rw [← Finset.sum_smul, ← Finset.sum_mul, deltaNorm, two_mul, add_smul]

variable [StarModule ℂ A]

theorem reflectorStar (hp : IsStarProjection P) :
    star (reflector P) = reflector P := by
  ext i j
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
  simp only [reflector, Matrix.of_apply, star_smul, star_mul, star_star, hp.isSelfAdjoint.star_eq]

theorem controlUnitary (hp : IsStarProjection P) :
    control P ∈ unitary (Matrix Labels Labels A) := by
  rw [Unitary.mem_iff, control, star_sub, star_one, reflectorStar hp]
  constructor <;> rw [sub_mul, one_mul, mul_sub, mul_one, reflectorSquare hp] <;> abel

end

section

variable {A : Type*} [Ring A]

/-- The same isometry attaches |00⟩ at every cut. -/
def attach : Matrix Labels Unit A := Matrix.of fun z _ ↦ if z=idle then 1 else 0

/-- An arbitrary left-register matrix acts identically on the right register. -/
def left (B : Matrix (Fin 3) (Fin 3) A) : Matrix Labels Labels A :=
  Matrix.of fun z w ↦ if z.2=w.2 then B z.1 w.1 else 0

theorem leftRow (B : Matrix (Fin 3) (Fin 3) A) (C : Matrix Labels Labels A) (j k : Labels) :
    (left B*C) j k = ∑ n : Fin 3, B j.1 n * C (n,j.2) k := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, left, ite_mul]

theorem leftProduct (B C : Matrix (Fin 3) (Fin 3) A) :
    left (B*C) = left B * left C := by
  ext i j
  rw [leftRow]
  by_cases h : i.2 = j.2 <;> simp [left, Matrix.mul_apply, h]

theorem leftOne : left (1 : Matrix (Fin 3) (Fin 3) A) = 1 := by
  ext ⟨i,r⟩ ⟨j,s⟩
  by_cases h : r = s <;> simp [left, Matrix.one_apply, h]

/-- A matrix on the right register acts identically on the left one. -/
def right (B : Matrix (Fin 3) (Fin 3) A) : Matrix Labels Labels A :=
  Matrix.of fun z w ↦ if z.1=w.1 then B z.2 w.2 else 0

theorem rightRow (B : Matrix (Fin 3) (Fin 3) A) (C : Matrix Labels Labels A) (j k : Labels) :
    (right B*C) j k = ∑ n : Fin 3, B j.2 n * C (j.1,n) k := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, right, ite_mul]

theorem complementary (B D : Matrix (Fin 3) (Fin 3) A)
    (h : ∀ i j k l, Commute (B i j) (D k l)) : Commute (left B) (right D) := by
  show left B * right D = right D * left B
  ext i j
  rw [leftRow, rightRow]
  simp [right, left, mul_ite, (h _ _ _ _).eq]

def sectorDiagonal (X Y : A) : Matrix (Fin 3) (Fin 3) A :=
  Matrix.diagonal fun i ↦ if i=0 then X else Y

variable [StarRing A]

theorem leftStar (B : Matrix (Fin 3) (Fin 3) A) :
    left (star B) = star (left B) := by
  ext i j
  by_cases h : i.2 = j.2 <;> simp [left, h, eq_comm (a:=j.2) (b:=i.2)]

theorem attachIsometry : (attach (A:=A))ᴴ * (attach (A:=A)) = 1 := by
  ext i j
  simp [Matrix.mul_apply, attach, mul_ite]

theorem attachCorner (C : Matrix Labels Labels A) :
    ((attach (A:=A))ᴴ * (C * (attach (A:=A)))) () () = C idle idle := by
  simp [Matrix.mul_apply, attach, ite_mul, mul_ite, apply_ite (star : A → A)]

end

section

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {P X Y : A}

theorem sectorIdentity (hp : IsStarProjection P) (hx : Commute P X) (hy : Commute P Y)
    (i : Fin 3) :
    (if i=0 then X else Y) * sector P i = sector P i * ((1-P)*X + P*Y) := by
  by_cases h : i=0
  · rw [sector, ite_eq_left h, ite_eq_left h, mul_add, ← mul_assoc, hp.one_sub.isIdempotentElem.eq,
      ← mul_assoc, hp.one_sub_mul_self, zero_mul, add_zero, mul_sub, sub_mul, hx.eq,
      mul_one, one_mul]
  · rw [sector, ite_eq_right h, ite_eq_right h, mul_smul_comm, smul_mul_assoc, mul_add, ← mul_assoc,
      hp.mul_one_sub_self, zero_mul, zero_add, ← mul_assoc, hp.isIdempotentElem.eq, hy.eq]

variable [StarModule ℂ A]

theorem actsOnCode (hp : IsStarProjection P) (U : Matrix Labels Labels A) (Z : A)
    (hU : ∀ z, (U * control P) z idle = control P z idle * Z) (i : Labels) :
    ((star (control P) * (U * control P)) * (attach (A:=A))) i () = attach i () * Z := by
  have he : (star (control P) * (U * control P)) i idle =
      (1 : Matrix Labels Labels A) i idle * Z := by
    rw [← (Unitary.mem_iff.mp (controlUnitary hp)).1, Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_mul]
    simp only [hU, mul_assoc]
  rw [Matrix.mul_apply]
  simp [attach, mul_ite, he, Matrix.one_apply]

/-- Every commuting logical X is recovered by the direct left lift. -/
theorem leftLift (hp : IsStarProjection P) (hx : Commute P X) (i : Labels) :
    ((star (control P) * (left (sectorDiagonal X X) * control P)) * (attach (A:=A))) i () =
      attach i () * X := by
  refine actsOnCode hp _ X ?_ i
  rintro ⟨a,b⟩
  rw [leftRow]
  have hw : (1-P)*X + P*X = X := by rw [← add_mul, sub_add_cancel, one_mul]
  have hs := sectorIdentity hp hx hx a
  rw [hw, ite_self] at hs
  by_cases h : a = b
  · subst b
    simpa [sectorDiagonal, Matrix.diagonal_apply, ite_mul, firstColumn, mul_ite] using hs
  · simp [sectorDiagonal, Matrix.diagonal_apply, ite_mul, firstColumn, mul_ite, h]

/-- A right diagonal lift recovers the logical sum of two corners.
Application to the commutant requires right coefficients in the
original commutant. -/
theorem rightLift (hp : IsStarProjection P) (hx : Commute P X) (hy : Commute P Y) (i : Labels) :
    ((star (control P) * (right (sectorDiagonal X Y) * control P)) * (attach (A:=A))) i () =
      attach i () * ((1-P)*X + P*Y) := by
  refine actsOnCode hp _ _ ?_ i
  rintro ⟨a,b⟩
  rw [rightRow]
  by_cases h : a = b
  · subst b
    simpa [sectorDiagonal, Matrix.diagonal_apply, ite_mul, firstColumn, mul_ite] using
      sectorIdentity hp hx hy a
  · simp [sectorDiagonal, Matrix.diagonal_apply, ite_mul, firstColumn, mul_ite, h, Ne.symm h]

end

section

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {P : A}

noncomputable def compress (P : A) (B : Matrix (Fin 3) (Fin 3) A) : A :=
  ((attach (A:=A))ᴴ * ((star (control P) * (left B * control P)) * (attach (A:=A)))) () ()

theorem compressDiagonal (P : A) (B : Matrix (Fin 3) (Fin 3) A) :
    compress P B = ∑ n : Fin 3, star (sector P n) * (B n n * sector P n) := by
  rw [compress, attachCorner, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, leftRow, firstColumn]
  simp [mul_ite, ite_mul, apply_ite (star : A → A)]

variable [StarModule ℂ A]

theorem compressFormula (hp : IsStarProjection P) (B : Matrix (Fin 3) (Fin 3) A) :
    compress P B = (1-P)*B 0 0*(1-P) +
      (1/2:ℂ) • (P * B 1 1 * P + P * B 2 2 * P) := by
  rw [compressDiagonal, Fin.sum_univ_three]
  simp [sector, hp.isSelfAdjoint.star_eq, star_smul, ampReal,
    smul_smul, ampSquare, smul_add, mul_assoc, add_assoc]

/-- Specialization to the simple tensor X ⊗ Y. -/
theorem compressTensor (hp : IsStarProjection P) (X : A) (Y : Matrix (Fin 3) (Fin 3) ℂ) :
    compress P (Y.map fun y ↦ y • X) =
      Y 0 0 • ((1-P)*X*(1-P)) + ((Y 1 1 + Y 2 2)/2) • (P*X*P) := by
  rw [compressFormula hp]
  simp [smul_add, smul_smul, add_mul, add_smul, div_eq_mul_inv, mul_comm (2:ℂ)⁻¹]

theorem compressCentral (hp : IsStarProjection P) (B : Matrix (Fin 3) (Fin 3) A) :
    Commute P (compress P B) := by
  rw [compressFormula hp]
  show P * _ = _ * P
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
    hp.mul_one_sub_self, hp.isIdempotentElem.eq, zero_mul, zero_add]
  simp only [mul_assoc, hp.one_sub_mul_self, hp.isIdempotentElem.eq, mul_zero, zero_add]

theorem compressIdentity (hp : IsStarProjection P) (X : A) :
    compress P ((1 : Matrix (Fin 3) (Fin 3) ℂ).map fun y ↦ y • X) = pinch P X := by
  rw [compressTensor hp]
  norm_num [pinch]

theorem compressRange (hp : IsStarProjection P) :
    Set.range (compress P) = {X : A | Commute P X} := by
  ext X
  constructor
  · rintro ⟨B,rfl⟩
    exact compressCentral hp B
  · intro hx
    exact ⟨_, (compressIdentity hp X).trans (pinchFixes hp hx)⟩

end

/-- In a represented complex C*-algebra the complete compressed image
has exactly the distance given by the commutator. -/
theorem codeDistance {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]
    [NormedAlgebra ℂ A] [StarModule ℂ A] {P : A}
    (hp : IsStarProjection P) (X : A) :
    Metric.infDist X (Set.range (compress P)) = ‖P*X-X*P‖ := by
  rw [compressRange hp, commutantDistance hp]

/-! ## The sector-conditional register entropy -/

/-- Trace out the second register of a two-register vector. -/
noncomputable def traceRight (v : Labels → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ ∑ k : Fin 3, v (i,k) * star (v (j,k))

theorem baseMarginal : traceRight base = Matrix.diagonal ![1,0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [traceRight, base, idle, Fin.sum_univ_three, Matrix.diagonal_apply]

theorem bellMarginal : traceRight bell = Matrix.diagonal ![0,1/2,1/2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [traceRight, bell, Fin.sum_univ_three, Matrix.diagonal_apply, ampReal, ampSquare]

/-- Entropy in the register basis. Both reduced states above are
diagonal in this basis. -/
noncomputable def diagonalEntropy (ρ : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  ∑ i : Fin 3, -(ρ i i).re * Real.log (ρ i i).re

/-- Average entropy conditioned on the sector, with sector-one probability p. -/
theorem conditionalEntropy (p : ℝ) :
    (1-p)*diagonalEntropy (traceRight base) + p*diagonalEntropy (traceRight bell) =
      p*Real.log 2 := by
  rw [baseMarginal, bellMarginal]
  norm_num [diagonalEntropy, Fin.sum_univ_three, Real.log_div]
  left
  ring

end AreaAlgebra.CutCode
