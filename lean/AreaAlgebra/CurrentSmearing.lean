import AreaAlgebra.CurrentTruncation
import AreaAlgebra.CurrentBoson

/-!
# The unbounded field from its annihilation estimate

Sum the commutator on a finite set of modes, then send that set to all
modes at fixed particle cutoff. Any given finite set of output
coordinates is unchanged for sufficiently large cutoff. This proves
the Hilbert space estimate on the untruncated domain.
-/

open Filter Topology Set
open scoped Classical ComplexConjugate
namespace AreaAlgebra.CurrentSmearing
open CurrentFock CurrentTruncation
noncomputable section

variable {ι : Type*} (u : Seq ι) (x : Domain ι) (s : Finset ι)

def plus (x : Domain ι) := ∑ i ∈ s, u i • C i x
def minus (x : Domain ι) := ∑ i ∈ s, conj (u i) • A i x

theorem adj (y : Domain ι) :
    inner ℂ (plus u s x) y = inner ℂ x (minus u s y) := by
  simp only [plus, minus, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (inner_smul_left (C i x) y (u i)).trans ((congrArg (conj (u i) * ·)
    (CurrentBoson.adj i x y)).trans (inner_smul_right x (A i y) (conj (u i))).symm)

theorem commute (i : ι) (h : i ∈ s) :
    A i (plus u s x) = plus u s (A i x) + u i • x := by
  simp only [plus, map_sum, map_smul, CurrentBoson.commutator, CurrentBoson.two,
    smul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem i h]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]

theorem relation :
    minus u s (plus u s x) = plus u s (minus u s x) +
      ((∑ i ∈ s, ‖u i‖ ^ 2 : ℝ) : ℂ) • x := by
  unfold minus
  rw [Finset.sum_congr rfl (fun i hi ↦ congrArg (conj (u i) • ·) (commute u x s i hi))]
  simp only [smul_add, Finset.sum_add_distrib, smul_smul, Complex.conj_mul',
    Complex.ofReal_sum, Complex.ofReal_pow, Finset.sum_smul]
  congr 1
  unfold plus
  simp only [map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ smul_comm _ _ _))

theorem creation :
    ‖plus u s x‖^2 = ‖minus u s x‖^2 + (∑ i ∈ s, ‖u i‖^2) * ‖x‖^2 := by
  have he : inner ℂ x (plus u s (minus u s x)) = inner ℂ (minus u s x) (minus u s x) := by
    rw [← inner_conj_symm, adj, inner_conj_symm]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
    Complex.ofReal_pow]
  erw [← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (plus u s x),
    adj, relation, inner_add_right, he, inner_self_eq_norm_sq_to_K]
  congr 1
  exact (inner_smul_right x x ((∑ i ∈ s, ‖u i‖ ^ 2 : ℝ) : ℂ)).trans
    (congrArg (_ * ·) (inner_self_eq_norm_sq_to_K x))

theorem sum_bound :
    ‖plus u s x + minus u s x‖ ≤ 2 * ‖minus u s x‖ + ‖u‖ * ‖x‖ := by
  have eq := creation u x s
  have le := mul_le_mul_of_nonneg_right (finite u s) (sq_nonneg ‖x‖)
  have bd : ‖plus u s x‖ ≤ ‖minus u s x‖ + ‖u‖ * ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith [mul_nonneg (norm_nonneg (minus u s x)) (mul_nonneg (norm_nonneg u) (norm_nonneg x))]
  exact (norm_add_le _ _).trans (by linarith)

variable (v : Space ι)

theorem lower (n : ℕ) (m : Occ ι) (i : ι) :
    down i (truncate v n).1 m =
      if Finsupp.degree m + 1 ≤ n then down i v m else 0 := by
  simp only [down_apply, coord, map_add, unit, Finsupp.degree_single, mul_ite, mul_zero]

theorem upper (n : ℕ) (m : Occ ι) (hm : Finsupp.degree m + 1 ≤ n) (i : ι) :
    up i (truncate v n).1 m = up i v m := by
  have le : Finsupp.degree (m - unit i) ≤ n :=
    (Finsupp.degree_mono tsub_le_self).trans (by omega)
  rw [up_apply, coord, ite_eq_left le, up_apply]

variable {R : ℝ} {a : Wave ι} {y : Wave ι}

/-- The negative-frequency sum has a Hilbert limit on each cutoff. -/
theorem limit (n : ℕ) (lo : ∀ m, HasSum (fun i ↦ conj (u i) * down i v m) (a m))
    (pos : 0 ≤ R) (bound : ∀ S : Finset (Occ ι), ∑ m ∈ S, ‖a m‖^2 ≤ R^2) :
    ∃ z : Space ι, ‖z‖ ≤ R ∧ Tendsto (fun s ↦ ‖minus u s (truncate v n)‖) atTop (𝓝 ‖z‖) := by
  obtain ⟨z,hz⟩ := annihilation v n u
  refine ⟨z, norm_le pos ?_, ?_⟩
  · intro S
    refine le_trans (Finset.sum_le_sum ?_) (bound S)
    intro m _
    have step : HasSum (fun i ↦ conj (u i) * down i (truncate v n).1 m) (z m) :=
      hz.mapL (lp.evalCLM ℂ (fun _ ↦ ℂ) 2 m)
    simp_rw [lower] at step
    by_cases h : Finsupp.degree m + 1 ≤ n
    · simp only [ite_eq_left h] at step
      rw [step.unique (lo m)]
    · simp only [ite_eq_right h, mul_zero] at step
      rw [step.unique hasSum_zero]
      simp
  · have eq (s : Finset ι) : ‖minus u s (truncate v n)‖ =
        ‖∑ i ∈ s, conj (u i) • (A i (truncate v n)).1‖ := by
      rw [← (embed ι).norm_map]
      simp only [minus, map_sum, map_smul]
      rfl
    simp_rw [eq]
    exact hz.norm

theorem element (n : ℕ) (m : Occ ι) (hm : Finsupp.degree m + 1 ≤ n)
    (value : HasSum (fun i ↦ u i * up i v m + conj (u i) * down i v m) (y m)) :
    Tendsto (fun s ↦ (plus u s (truncate v n) + minus u s (truncate v n)).1 m)
      atTop (𝓝 (y m)) := by
  have eq (s : Finset ι) : (plus u s (truncate v n) + minus u s (truncate v n)).1 m =
      ∑ i ∈ s, (u i * up i v m + conj (u i) * down i v m) := by
    change embed ι (plus u s (truncate v n) + minus u s (truncate v n)) m = _
    simp only [plus, minus, map_add, map_sum, map_smul, lp.coeFn_add, lp.coeFn_sum,
      Pi.add_apply, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib]
    change (∑ i ∈ s, u i * up i (truncate v n).1 m) +
      (∑ i ∈ s, conj (u i) * down i (truncate v n).1 m) = _
    simp only [upper v n m hm, lower, ite_eq_left hm]
  simp_rw [eq]
  exact value

theorem field (coord : ∀ m, HasSum (fun i ↦ u i * up i v m + conj (u i) * down i v m)
    (y m)) (lo : ∀ m, HasSum (fun i ↦ conj (u i) * down i v m) (a m))
    (pos : 0 ≤ R) (bound : ∀ S : Finset (Occ ι), ∑ m ∈ S, ‖a m‖^2 ≤ R^2) :
    ∀ S : Finset (Occ ι), ∑ m ∈ S, ‖y m‖^2 ≤ (2 * R + ‖u‖ * ‖v‖)^2 := by
  intro S
  let n := S.sup Finsupp.degree + 1
  obtain ⟨z,hz,lim⟩ := limit u v n lo pos bound
  let V := fun s ↦ plus u s (truncate v n) + minus u s (truncate v n)
  have l : Tendsto (fun s ↦ ∑ m ∈ S, ‖(V s).1 m‖^2) atTop (𝓝 (∑ m ∈ S, ‖y m‖^2)) :=
    tendsto_finsetSum S fun m hm ↦
      (element u v n m (Nat.add_le_add_right (Finset.le_sup hm) 1) (coord m)).norm.pow 2
  refine le_trans (le_of_tendsto_of_tendsto' l
    (((lim.const_mul 2).add_const (‖u‖ * ‖truncate v n‖)).pow 2) ?_) ?_
  · intro s
    exact (finite (V s).1 S).trans (pow_le_pow_left₀ (norm_nonneg _) (sum_bound u (truncate v n) s) 2)
  · exact pow_le_pow_left₀ (by positivity) (add_le_add
      (mul_le_mul_of_nonneg_left hz (by norm_num))
      (mul_le_mul_of_nonneg_left (contract v n) (norm_nonneg _))) 2

end
end AreaAlgebra.CurrentSmearing
