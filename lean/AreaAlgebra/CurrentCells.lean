import AreaAlgebra.CurrentTests
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open Set Real Function
open scoped AreaAlgebra.CurrentTests
open AreaAlgebra.CurrentTests

/-!
# Smooth partitions for the local current commutator

The difference of two successive translates of a smooth step gives a
window of width two. Multiplication by its translates at scale 1/n
partitions both tests on the same grid. At most five indices can meet
each cell, including contacts of closed supports at a single point.
-/

namespace AreaAlgebra.CurrentCells

/-- Support, height and first-derivative bounds for one localized test. -/
def Localized (B : ℝ) (n : ℕ) (a : ℝ) (u : Line) : Prop :=
  tsupport u ⊆ Icc (a - 4/(n:ℝ)) (a + 4/(n:ℝ)) ∧
  (∀ x, |u x| ≤ B) ∧ (∀ x, |d u x| ≤ B*(n:ℝ))

noncomputable section

/-- The window and its derivative are fixed compactly supported tests. -/
def window : Line where
  toFun x := smoothTransition x - smoothTransition (x-1)
  contDiff' := smoothTransition.contDiff.sub
    (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  hasCompactSupport' := by
    refine HasCompactSupport.intro (K := Icc 0 2) isCompact_Icc ?_
    intro x hx
    by_cases h : x ≤ 0
    · rw [smoothTransition.zero_of_nonpos h, smoothTransition.zero_of_nonpos (by linarith),
        sub_zero]
    · have h' : 2 < x := lt_of_not_ge (fun h' ↦ hx ⟨(not_le.mp h).le, h'⟩)
      rw [smoothTransition.one_of_one_le (by linarith : 1 ≤ x),
        smoothTransition.one_of_one_le (by linarith : 1 ≤ x - 1), sub_self]
  tsupport_subset' := subset_univ _

/-- The translated grid uses integer labels starting to the left of both supports. -/
def cell (f : Line) (R n i : ℕ) : Line :=
  ⟨(window ∘ fun x : ℝ ↦ (n:ℝ)*(x+R)-i) * (f : ℝ → ℝ),
    (window.contDiff.comp ((contDiff_const.mul (contDiff_id.add contDiff_const)).sub
      contDiff_const)).mul f.contDiff, f.hasCompactSupport.mul_left, subset_univ _⟩

theorem cell_apply (f : Line) (R n i : ℕ) (x : ℝ) :
    cell f R n i x = window ((n:ℝ)*(x+R)-i) * f x := rfl

/-- Successive transitions telescope exactly on the whole support. -/
theorem reconstruct (f : Line) {R n : ℕ} (hn : 0 < n)
    (room : ∀ x ∈ tsupport f, 1 ≤ x + R ∧ x ≤ R) :
    ∑ i ∈ Finset.range (2*R*n), cell f R n i = f := by
  apply TestFunction.ext
  intro x
  let ev : Line →+ ℝ := ⟨⟨fun u ↦ u x, rfl⟩, fun _ _ ↦ rfl⟩
  let q (i : ℕ) := smoothTransition ((n:ℝ)*(x+R)-i) * f x
  have move (i : ℕ) : ev (cell f R n i) = q i - q (i+1) := by
    change (smoothTransition ((n:ℝ)*(x+R)-i) -
      smoothTransition ((n:ℝ)*(x+R)-i-1)) * f x = _
    simp only [q, Nat.cast_add, Nat.cast_one, ← sub_sub, sub_mul]
  change ev (∑ i ∈ Finset.range (2*R*n), cell f R n i) = f x
  rw [map_sum]
  simp_rw [move]
  rw [Finset.sum_range_sub']
  by_cases hx : f x = 0
  · simp [q, hx]
  obtain ⟨hleft,hright⟩ := room x (subset_tsupport f hx)
  have hn' : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have h₀ : 1 ≤ (n:ℝ)*(x+R) := one_le_mul_of_one_le_of_one_le hn' hleft
  have hN : (n:ℝ)*(x+R) - ↑(2*R*n) ≤ 0 := by
    push_cast
    linarith [mul_le_mul_of_nonneg_left hright (Nat.cast_nonneg (α := ℝ) n)]
  unfold q
  rw [Nat.cast_zero, sub_zero, smoothTransition.one_of_one_le h₀,
    smoothTransition.zero_of_nonpos hN, one_mul, zero_mul, sub_zero]

/-- Every point of the closed support lies within the two adjacent grid intervals. -/
theorem strip (f : Line) (R n i : ℕ) {x : ℝ} (hx : x ∈ tsupport (cell f R n i)) :
    (i:ℝ) ≤ n*(x+R) ∧ n*(x+R) ≤ (i:ℝ)+2 := by
  have h : tsupport (cell f R n i) ⊆
      (fun z : ℝ ↦ (n:ℝ)*(z+R)-i) ⁻¹' Icc 0 2 := by
    refine closure_minimal ?_ (isClosed_Icc.preimage (by fun_prop))
    intro z hz
    change cell f R n i z ≠ 0 at hz
    change (n:ℝ)*(z+R)-i ∈ Icc 0 2
    have hw : window ((n:ℝ)*(z+R)-i) ≠ 0 := (mul_ne_zero_iff.mp hz).1
    generalize (n:ℝ)*(z+R)-i = w at hw ⊢
    change smoothTransition w - smoothTransition (w-1) ≠ 0 at hw
    constructor
    · by_contra! h
      rw [smoothTransition.zero_of_nonpos h.le,
        smoothTransition.zero_of_nonpos (by linarith), sub_zero] at hw
      exact hw rfl
    · by_contra! h
      rw [smoothTransition.one_of_one_le (by linarith : 1 ≤ w),
        smoothTransition.one_of_one_le (by linarith : 1 ≤ w-1), sub_self] at hw
      exact hw rfl
  have h' : (n:ℝ)*(x+R)-i ∈ Icc 0 2 := h hx
  constructor <;> linarith [h'.1, h'.2]

/-- Indices at distance at most two admit a common center. -/
theorem common (f : Line) (R : ℕ) {n i j : ℕ} (hn : 0 < n)
    (hi : i ≤ j+2) (hj : j ≤ i+2) :
    tsupport (cell f R n j) ⊆
      Icc ((i:ℝ)/n - R - 4/(n:ℝ)) ((i:ℝ)/n - R + 4/(n:ℝ)) := by
  intro x hx
  obtain ⟨hl,hr⟩ := strip f R n j hx
  have h₁ : (i:ℝ) ≤ j+2 := by exact_mod_cast hi
  have h₂ : (j:ℝ) ≤ i+2 := by exact_mod_cast hj
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  constructor
  · apply (mul_le_mul_iff_right₀ hn').mp
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hn'.ne', mul_div_cancel₀ _ hn'.ne']
    linarith
  · apply (mul_le_mul_iff_right₀ hn').mp
    rw [mul_add, mul_sub, mul_div_cancel₀ _ hn'.ne', mul_div_cancel₀ _ hn'.ne']
    linarith

private theorem bounded (f : Line) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C ∧ |d f x| ≤ C := by
  obtain ⟨A,hA⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  obtain ⟨B,hB⟩ := (d f).hasCompactSupport.exists_bound_of_continuous (d f).continuous
  simp only [Real.norm_eq_abs] at hA hB
  exact ⟨max A B, (abs_nonneg _).trans ((hA 0).trans (le_max_left _ _)),
    fun x ↦ ⟨(hA x).trans (le_max_left _ _), (hB x).trans (le_max_right _ _)⟩⟩

/-- Only one factor of the inverse mesh occurs on differentiation. -/
theorem cellBound (f : Line) : ∃ B : ℝ, 0 ≤ B ∧ ∀ R n i : ℕ, 0 < n →
    (∀ x, |cell f R n i x| ≤ B) ∧ (∀ x, |d (cell f R n i) x| ≤ B*(n:ℝ)) := by
  obtain ⟨A,hA,fa⟩ := bounded f
  obtain ⟨K,hK,wk⟩ := bounded window
  refine ⟨2*(K*A), by positivity, fun R n i hn ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · rw [cell_apply, abs_mul]
    exact (mul_le_mul (wk _).1 (fa x).1 (abs_nonneg _) hK).trans
      (by linarith [mul_nonneg hK hA])
  · let z := (n:ℝ)*(x+R)-i
    have hz : HasDerivAt (fun y : ℝ ↦ (n:ℝ)*(y+R)-i) (n:ℝ) x := by
      simpa only [mul_one] using
        ((((hasDerivAt_id' x).add_const (R:ℝ)).const_mul (n:ℝ)).sub_const (i:ℝ))
    have hd : d (cell f R n i) x = d window z * n * f x + window z * d f x := by
      rw [d_apply]
      exact (((hasDeriv window z).comp x hz).mul (hasDeriv f x)).deriv
    have hn' : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
    rw [hd]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    calc
      _ ≤ K*n*A + K*A := add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_right (wk z).2 (Nat.cast_nonneg n))
          (fa x).1 (abs_nonneg _) (by positivity))
        (mul_le_mul (wk z).1 (fa x).2 (abs_nonneg _) hK)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hn' (mul_nonneg hK hA)]

/-- Count by the first index and one of five possible offsets. -/
theorem neighbors (I : Finset ℕ) :
    ((I ×ˢ I).filter fun p ↦ p.1 ≤ p.2+2 ∧ p.2 ≤ p.1+2).card ≤ I.card * 5 := by
  let code : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1, p.2+2-p.1)
  suffices h : ((I ×ˢ I).filter fun p ↦ p.1 ≤ p.2+2 ∧ p.2 ≤ p.1+2).card ≤
      (I ×ˢ Finset.range 5).card by simpa [Finset.card_product] using h
  apply Finset.card_le_card_of_injOn code
  · rintro ⟨i,j⟩ h
    obtain ⟨hij,_,hj⟩ := Finset.mem_filter.mp h
    exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp hij).1, Finset.mem_range.mpr
      (show j+2-i < 5 by dsimp at hj; omega)⟩
  · rintro ⟨i,j⟩ h ⟨k,l⟩ h' eq
    obtain ⟨_,hi,_⟩ := Finset.mem_filter.mp h
    obtain ⟨_,hk,_⟩ := Finset.mem_filter.mp h'
    simp only [code, Prod.mk.injEq] at hi hk eq ⊢
    omega

/-- A common smooth partition of two arbitrary tests, with a linear
number of possible interactions and bounds uniform in the mesh. -/
theorem partition (f g : Line) :
    ∃ M B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 0 < n →
    ∃ (I J : Finset ℕ) (u v : ℕ → Line) (s : Finset (ℕ × ℕ)),
      (∑ i ∈ I, u i) = f ∧ (∑ j ∈ J, v j) = g ∧
      s ⊆ I ×ˢ J ∧ (s.card : ℝ) ≤ M*n ∧
      (∀ p ∈ I ×ˢ J, p ∉ s → apart (u p.1) (v p.2)) ∧
      (∀ p ∈ s, ∃ a : ℝ, Localized B n a (u p.1) ∧ Localized B n a (v p.2)) := by
  obtain ⟨r, hr⟩ := (f.hasCompactSupport.isCompact.union
    g.hasCompactSupport.isCompact).isBounded.subset_ball 0
  obtain ⟨R,hR⟩ := exists_nat_gt (r+1)
  have room (x : ℝ) (hx : x ∈ tsupport f ∪ tsupport g) : 1 ≤ x+R ∧ x ≤ R := by
    have h := Metric.mem_ball.mp (hr hx)
    rw [Real.dist_eq, sub_zero, abs_lt] at h
    constructor <;> linarith [h.1,h.2]
  obtain ⟨F,hF,bf⟩ := cellBound f
  obtain ⟨G,_,bg⟩ := cellBound g
  refine ⟨10*R, max F G, hF.trans (le_max_left _ _), fun n hn ↦ ?_⟩
  let I := Finset.range (2*R*n)
  let s := (I ×ˢ I).filter fun p ↦ p.1 ≤ p.2+2 ∧ p.2 ≤ p.1+2
  refine ⟨I, I, cell f R n, cell g R n, s,
    reconstruct f hn (fun x hx ↦ room x (.inl hx)),
    reconstruct g hn (fun x hx ↦ room x (.inr hx)), Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · have h : (s.card : ℝ) ≤ (I.card : ℝ) * 5 := by exact_mod_cast neighbors I
    refine h.trans (le_of_eq ?_)
    unfold I
    rw [Finset.card_range]
    push_cast
    ring
  · intro p hp far
    apply Set.disjoint_left.mpr
    intro x h₁ h₂
    obtain ⟨l₁,r₁⟩ := strip f R n p.1 h₁
    obtain ⟨l₂,r₂⟩ := strip g R n p.2 h₂
    apply far
    refine Finset.mem_filter.mpr ⟨hp, ?_, ?_⟩
    · exact_mod_cast l₁.trans r₂
    · exact_mod_cast l₂.trans r₁
  · intro p hp
    obtain ⟨_,hi,hj⟩ := Finset.mem_filter.mp hp
    obtain ⟨hf,hdf⟩ := bf R n p.1 hn
    obtain ⟨hg,hdg⟩ := bg R n p.2 hn
    have hF' := le_max_left F G
    have hG' := le_max_right F G
    exact ⟨(p.1:ℝ)/n-R,
      ⟨common f R hn (by omega) (by omega), fun x ↦ (hf x).trans hF',
        fun x ↦ (hdf x).trans (mul_le_mul_of_nonneg_right hF' (Nat.cast_nonneg n))⟩,
      ⟨common g R hn hi hj, fun x ↦ (hg x).trans hG',
        fun x ↦ (hdg x).trans (mul_le_mul_of_nonneg_right hG' (Nat.cast_nonneg n))⟩⟩

end
end AreaAlgebra.CurrentCells
