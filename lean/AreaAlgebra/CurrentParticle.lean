import AreaAlgebra.CurrentBoson
import AreaAlgebra.CurrentDirect

/-!
# A one-particle embedding and a test for a stress witness

Each mode of any one-particle Hilbert basis goes to the corresponding
occupation vector. Support at occupations of sizes one and two, with one
nonzero size-one coefficient, suffices for the closed-span hypotheses
of the projection theorem. Infinite superpositions are allowed.
-/

open Filter Topology Set
open scoped Classical
namespace AreaAlgebra.CurrentParticle
open CurrentFock CurrentBoson CurrentStress
noncomputable section

variable {ι R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R]

/-- Orthogonal coordinate lines for the one-particle subspace. -/
def axis (i : ι) : ℂ →ₗᵢ[ℂ] Space ι :=
  LinearIsometry.toSpanSingleton ℂ (Space ι) (v := embed ι (state (unit i)))
    (by rw [basis, lp.norm_single (by norm_num), norm_one])

theorem axes (ι : Type*) : OrthogonalFamily ℂ (fun _ : ι ↦ ℂ) axis := by
  intro i j h x y
  have ne : unit i ≠ unit j := fun eq ↦ h (Finsupp.single_left_injective one_ne_zero eq)
  simp only [axis, LinearIsometry.toSpanSingleton_apply, inner_smul_left, inner_smul_right,
    (embed ι).inner_map_map, orthogonal, ite_eq_right ne, mul_zero]

def one (b : HilbertBasis ι ℂ R) : R →ₗᵢ[ℂ] Space ι :=
  (axes ι).linearIsometry.comp b.repr.toLinearIsometry

theorem one_basis (b : HilbertBasis ι ℂ R) (i : ι) :
    one b (b i) = embed ι (C i (state 0)) := by
  change (axes ι).linearIsometry (b.repr (b i)) = _
  rw [b.repr_self, (axes ι).linearIsometry_apply_single, single, axis,
    LinearIsometry.toSpanSingleton_apply, one_smul]

/-- Every word is a weighted shift, so pointwise domination persists. -/
theorem dominate {x y : Wave ι} (h : ∀ m, ‖x m‖ ≤ ‖y m‖)
    (w : List (ι ⊕ ι)) (m : Occ ι) : ‖run w x m‖ ≤ ‖run w y m‖ := by
  induction w generalizing x y with
  | nil => exact h _
  | cons s w ih =>
    cases s with
    | inl i =>
      apply ih (x := up i x) (y := up i y)
      intro n
      rw [up_apply, up_apply, norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)
    | inr i =>
      apply ih (x := down i x) (y := down i y)
      intro n
      rw [down_apply, down_apply, norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

theorem smaller {x : Wave ι} (y : Domain ι) (h : ∀ m, ‖x m‖ ≤ ‖y.1 m‖) :
    ∀ w, Memℓp (run w x) 2 :=
  fun w ↦ Memℓp.mono (memℓp_norm_iff.mpr (y.2 w)) (dominate h w)

def singlePart (x : Domain ι) : Domain ι :=
  let v : Wave ι := fun m ↦ if m ∈ range unit then x.1 m else 0
  let h := smaller (x := v) x (by
    intro m
    change ‖if m ∈ range unit then x.1 m else 0‖ ≤ _
    split <;> simp)
  ⟨⟨v,h []⟩,h⟩

theorem coefficient (x : Domain ι) (m : Occ ι) :
    (singlePart x).1 m = if m ∈ range unit then x.1 m else 0 := rfl

/-- Approximate on the common domain using only the nonzero coordinates. -/
theorem supported (v : Domain ι) (S : Submodule ℂ (Domain ι))
    (h : ∀ m, v.1 m ≠ 0 → state m ∈ S) : v ∈ closure (↑S : Set (Domain ι)) := by
  rw [(embed ι).isometry.isEmbedding.isInducing.closure_eq_preimage_closure_image]
  change v.1 ∈ closure ((embed ι) '' (↑S : Set (Domain ι)))
  apply mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top v.1)
  apply Eventually.of_forall
  intro s
  refine ⟨∑ m ∈ s, v.1 m • state m, ?_, ?_⟩
  · apply S.sum_mem
    intro m _
    by_cases hz : v.1 m = 0
    · simp [hz]
    · exact S.smul_mem _ (h m hz)
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [map_smul, basis, ← lp.single_smul, smul_eq_mul, mul_one]

/-- An occupation test on a single vector, independent of projected data. -/
structure Signal (x : Domain ι) : Prop where
  shape : ∀ m, x.1 m ≠ 0 → m ∈ range unit ∨ ∃ i j, m = unit j + unit i
  present : ∃ i, x.1 (unit i) ≠ 0

theorem sectors {x : Domain ι} (h : Signal x) :
    Sectors (field ι) (x - singlePart x) (singlePart x) := by
  constructor
  · apply supported
    intro m hm
    change x.1 m - (singlePart x).1 m ≠ 0 at hm
    rw [coefficient] at hm
    by_cases hu : m ∈ range unit
    · simp [hu] at hm
    rw [ite_eq_right hu, sub_zero] at hm
    obtain ⟨i,j,rfl⟩ := (h.shape m hm).resolve_left hu
    have hc : C i (C j (state 0)) ∈ Submodule.span ℂ
        (range fun z : ι × ι ↦ C z.1 (C z.2 (state 0))) :=
      Submodule.subset_span ⟨(i,j),rfl⟩
    rw [single, create] at hc
    exact (Submodule.smul_mem_iff _ (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (by positivity : 0 < (unit j i : ℝ) + 1)).ne')).mp hc
  · apply supported
    intro m hm
    rw [coefficient] at hm
    by_cases hu : m ∈ range unit
    · obtain ⟨i,rfl⟩ := hu
      exact Submodule.subset_span ⟨i,single i⟩
    · simp [hu] at hm
  · obtain ⟨i,hi⟩ := h.present
    intro hz
    have eq := coefficient x (unit i)
    rw [hz, ite_eq_left (mem_range_self i)] at eq
    exact hi eq.symm

theorem witness {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {j : K →ₗᵢ[ℂ] Space ι} {t : Domain ι} (s : Signal t) (fixed : CurrentLemma.P j t.1 = t.1) :
    CurrentDirect.Witness (field ι) (embed ι) j := by
  refine ⟨_,_,sectors s,?_⟩
  rw [sub_add_cancel]
  exact fixed

end
end AreaAlgebra.CurrentParticle
