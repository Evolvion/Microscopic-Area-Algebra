import AreaAlgebra.CurrentTests

/-!
# Bounds for a centered coordinate on a mesh cell

For tests supported within 4/n of the chosen center, each multiplication
by x-a costs at most 5/n in the maximum of the value and the derivative
divided by n. The square root of the support length provides the remaining
power of n in the two L² bounds for the vacuum commutator.
-/

open Filter MeasureTheory Set

namespace AreaAlgebra.CurrentCellBounds
open CurrentTests

variable {a N B : ℝ} {u : Line}

theorem centered (a : ℝ) (u : Line) (x : ℝ) :
    (X - a • 1) u x = (x-a) * u x := by
  change x * u x - a * u x = _
  rw [sub_mul]

/-- The extra term from the derivative of the centered coordinate is
the original test. Centering does not enlarge the support. -/
theorem derivative (a : ℝ) (u : Line) :
    d ((X - a • 1) u) = u + (X - a • 1) (d u) := by
  change d (X u - a • u) = u + (X (d u) - a • d u)
  rw [map_sub, map_smul, product, add_sub_assoc]

theorem supported (a : ℝ) (u : Line) : tsupport ((X - a • 1) u) ⊆ tsupport u := by
  rw [show (⇑((X - a • 1) u)) = fun x ↦ (x-a) * u x from funext (centered a u)]
  exact tsupport_mul_subset_right

theorem derivativeSupported (u : Line) : tsupport (d u) ⊆ tsupport u := by
  rw [show (⇑(d u)) = deriv u from funext (d_apply u)]
  exact tsupport_deriv_subset

/-- The induction tracks both bounds with one constant. -/
theorem envelope (hN : 0 < N) (hB : 0 ≤ B)
    (supp : tsupport u ⊆ Icc (a - 4/N) (a + 4/N))
    (val : ∀ x, |u x| ≤ B) (der : ∀ x, |d u x| ≤ B*N) (i : ℕ) :
    let v := ((X - a • 1)^i) u
    let M := (5/N)^i * B
    tsupport v ⊆ Icc (a - 4/N) (a + 4/N) ∧
    ∀ x ∈ Icc (a - 4/N) (a + 4/N), |v x| ≤ M ∧ |d v x| ≤ M*N := by
  induction i with
  | zero =>
    simp only [pow_zero, one_mul, Module.End.one_apply]
    exact ⟨supp, fun x _ ↦ ⟨val x, der x⟩⟩
  | succ i ih =>
    let v := ((X - a • 1)^i) u
    let M := (5/N)^i * B
    have hm : 0 ≤ M := by unfold M; positivity
    rw [pow_succ', Module.End.mul_apply, pow_succ', mul_assoc]
    refine ⟨(supported a v).trans ih.1, ?_⟩
    intro x hx
    have rad : |x-a| ≤ 4/N := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨hv,hd⟩ := ih.2 x hx
    constructor
    · rw [centered, abs_mul]
      exact mul_le_mul (rad.trans (div_le_div_of_nonneg_right (by norm_num) hN.le))
        hv (abs_nonneg _) (by positivity)
    · rw [derivative, add_apply, centered]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      refine (add_le_add hv (mul_le_mul rad hd (abs_nonneg _) (by positivity))).trans ?_
      change M + 4/N * (M*N) ≤ 5/N * M * N
      exact le_of_eq (by field_simp; ring)

/-- Integrate a uniform bound only over the support interval. The
constant 3 bounds the square root of 8. -/
theorem normBound (hN : 0 < N) (hB : 0 ≤ B)
    (supp : tsupport u ⊆ Icc (a - 4/N) (a + 4/N))
    (val : ∀ x ∈ Icc (a - 4/N) (a + 4/N), |u x| ≤ B) :
    q u ≤ 3 * B / Real.sqrt N := by
  let K := Icc (a - 4/N) (a + 4/N)
  have length : volume.real K = 8/N := by
    unfold K
    rw [Real.volume_real_Icc, show a + 4/N - (a - 4/N) = 8/N by ring,
      max_eq_left (by positivity)]
  have out : ∀ x ∉ K, u x ^ 2 = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (supp h)), sq, zero_mul]
  have bd : (∫ x in K, u x ^ 2) ≤ ∫ _ in K, B ^ 2 := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦ sq_nonneg (u x))
      (integrableOn_const (μ := volume) (C := B^2) isCompact_Icc.measure_lt_top.ne) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := K) measurableSet_Icc] with x hx
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hB).mpr (val x hx)
  apply (sq_le_sq₀ (q_nonneg _) (by positivity : 0 ≤ 3 * B / Real.sqrt N)).mp
  rw [q_sq, ← setIntegral_eq_integral_of_forall_compl_eq_zero out, div_pow, Real.sq_sqrt hN.le]
  rw [setIntegral_const, smul_eq_mul, length] at bd
  refine bd.trans ?_
  rw [div_mul_eq_mul_div, mul_pow]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) hN.le

/-- The scale r = 1/√n is common to every test at this mesh size and
the constant A = 75 B works for powers zero, one and two. -/
theorem sizes (B : ℝ) (hB : 0 ≤ B) :
    ∃ A : ℝ, ∀ n : ℕ, 0 < n → ∃ r : ℝ, 0 < r ∧ ∀ (a : ℝ) (u : Line),
      tsupport u ⊆ Set.Icc (a - 4/(n:ℝ)) (a + 4/(n:ℝ)) →
      (∀ x, |u x| ≤ B) → (∀ x, |d u x| ≤ B*(n:ℝ)) →
      CurrentForm.CellSize d (X - a • 1) q A r n u := by
  refine ⟨75*B, fun n hn ↦ ?_⟩
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs := Real.sqrt_pos.mpr hp
  refine ⟨(Real.sqrt n)⁻¹, inv_pos.mpr hs, ?_⟩
  intro a u supp val der i hi
  obtain ⟨hv,h⟩ := envelope hp hB supp val der i
  have p : (5/(n:ℝ))^i * B ≤ 25 * B / (n:ℝ)^i := by
    rw [div_pow, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hB) (by positivity)
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5) hi).trans_eq (by norm_num)
  constructor
  · have hb := normBound hp (by positivity : 0 ≤ 25*B/(n:ℝ)^i) hv
      (fun x hx ↦ (h x hx).1.trans p)
    exact hb.trans_eq (by ring)
  · have hb := normBound hp (by positivity : 0 ≤ 25*B/(n:ℝ)^i*n)
      ((derivativeSupported _).trans hv)
      (fun x hx ↦ (h x hx).2.trans (mul_le_mul_of_nonneg_right p hp.le))
    have he : (n:ℝ) / Real.sqrt n = Real.sqrt n :=
      (div_eq_iff hs.ne').mpr (by rw [← sq, Real.sq_sqrt hp.le])
    refine hb.trans_eq ?_
    rw [div_inv_eq_mul]
    calc
      _ = 75*B*((n:ℝ) / Real.sqrt n)/(n:ℝ)^i := by ring
      _ = _ := by rw [he]

end AreaAlgebra.CurrentCellBounds
