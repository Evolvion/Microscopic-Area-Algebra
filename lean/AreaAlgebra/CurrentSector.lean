import AreaAlgebra.CurrentStress

/-!
# A fixed vector with one and two particles

Only the free creation and annihilation rules and a compression on a
common domain enter this comparison. The signal can be the linear term
of any fixed vector in the sum of the first two sectors. In particular
there is no second stress flow and no differentiation of operator products.
-/

open Set
namespace AreaAlgebra.CurrentSector
open CurrentTransfer CurrentStress

variable {F H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  {p : Field F H} {q : Field F D} {k : H →ₗᵢ[ℂ] D} {ρ : ℝ}
  {a b : D}

/-- Matrix elements of the ambient creation operator on the smaller
domain. The compressed field p is already divided by the norm ratio. -/
structure Compression (p : Field F H) (q : Field F D) (k : H →ₗᵢ[ℂ] D) (ρ : ℝ) : Prop where
  common : k p.Ω = q.Ω
  create : ∀ f x y, inner ℂ (q.C f (k x)) (k y) = (ρ : ℂ) * inner ℂ (p.C f x) y
  two : ∀ f g, inner ℂ (p.C f p.Ω) (p.C g p.Ω) = inner ℂ (q.C f q.Ω) (q.C g q.Ω)

/-- The discrepancy between a normalized compressed single and ρ times
the original single has no vacuum or one-particle component. -/
theorem Compression.discrepancy (h : Compression p q k ρ) (g : F) :
    let w := k (p.C g p.Ω) - ρ • q.C g q.Ω
    inner ℂ w q.Ω = 0 ∧ ∀ f, inner ℂ w (q.C f q.Ω) = 0 := by
  dsimp only
  constructor
  · rw [inner_sub_left, ← Complex.coe_smul, inner_smul_left, q.adj, q.vac, inner_zero_right,
      ← h.common, k.inner_map_map, p.adj, p.vac, inner_zero_right, mul_zero, sub_zero]
  · intro f
    have e := h.create f p.Ω (p.C g p.Ω)
    rw [h.common, h.two] at e
    rw [← inner_conj_symm, inner_sub_right, ← Complex.coe_smul, inner_smul_right,
      e, sub_self, map_zero]

/-- Test the discrepancy against annihilated finite probes. Only the
bounded scalar pairing is extended to their closed spans. -/
theorem orthogonal (s : Sectors q a b) {w : D} (zero : inner ℂ w q.Ω = 0)
    (one : ∀ f, inner ℂ w (q.C f q.Ω) = 0) (f : F) :
    inner ℂ (q.C f w) (a+b) = 0 := by
  rw [inner_add_right]
  have ha : inner ℂ (q.C f w) a = 0 := by
    refine CurrentCyclicity.orthogonalSpan ?_ s.pair
    rintro _ ⟨⟨u,v⟩,rfl⟩
    rw [q.adj, q.ccr, q.ccr, q.vac, map_zero, zero_add, map_smul,
      inner_add_right, inner_smul_right, inner_smul_right, one, one, mul_zero, mul_zero, add_zero]
  rw [ha, zero_add]
  refine CurrentCyclicity.orthogonalSpan ?_ s.single
  rintro _ ⟨u,rfl⟩
  rw [q.adj, q.ccr, q.vac, map_zero, zero_add, inner_smul_right, zero, mul_zero]

theorem singlePair (s : Sectors q a b) (f g : F) :
    inner ℂ (q.C f (q.C g q.Ω)) b = 0 := by
  refine CurrentCyclicity.orthogonalSpan ?_ s.single
  rintro _ ⟨u,rfl⟩
  rw [← inner_conj_symm, CurrentPairs.orthogonal q.vac q.adj q.ccr, map_zero]

/-- The witness need not belong to the domain of the compressed field.
Only its matrix elements against creations of smooth inputs enter. -/
def Tests (p : Field F H) (q : Field F D) (k : H →ₗᵢ[ℂ] D) (ρ : ℝ) (v : D) : Prop :=
  ∀ f x, inner ℂ (q.C f (k x)) v = (ρ : ℂ) * inner ℂ (k (p.C f x)) v

/-- The factor ρ from compression cancels the ρ in the single.
In particular the pair coefficient is unchanged. -/
theorem Compression.pair (h : Compression p q k ρ) (pos : 0 < ρ)
    (s : Sectors q a b) (test : Tests p q k ρ (a+b)) (f g : F) :
    inner ℂ (k (p.C f (p.C g p.Ω))) (a+b) = inner ℂ (q.C f (q.C g q.Ω)) (a + ρ⁻¹ • b) := by
  obtain ⟨zero,one⟩ := h.discrepancy g
  have eq := orthogonal s zero one f
  have hc := test f (p.C g p.Ω)
  rw [map_sub, ← Complex.coe_smul, map_smul, inner_sub_left, hc, inner_smul_left,
    Complex.conj_ofReal, inner_add_right (x := q.C f (q.C g q.Ω)), singlePair s, add_zero] at eq
  rw [inner_add_right (x := q.C f (q.C g q.Ω)), ← Complex.coe_smul, inner_smul_right, singlePair s, mul_zero, add_zero]
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr pos.ne') (sub_eq_zero.mp eq)

/-- The surviving single coefficient is increased by 1/ρ. -/
theorem Compression.single (h : Compression p q k ρ) (pos : 0 < ρ)
    (s : Sectors q a b) (test : Tests p q k ρ (a+b)) (f : F) :
    inner ℂ (k (p.C f p.Ω)) (a+b) = inner ℂ (q.C f q.Ω) (a + ρ⁻¹ • b) := by
  have ha : inner ℂ (q.C f q.Ω) a = 0 := by
    refine CurrentCyclicity.orthogonalSpan ?_ s.pair
    rintro _ ⟨⟨u,v⟩,rfl⟩
    exact CurrentPairs.orthogonal q.vac q.adj q.ccr f u v
  have hc := test f p.Ω
  rw [h.common, inner_add_right, ha, zero_add] at hc
  rw [inner_add_right (x := q.C f q.Ω), ha, zero_add, ← Complex.coe_smul, inner_smul_right, hc,
    Complex.ofReal_inv, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr pos.ne')]

/-- One invariant vector suffices. The two mode families need only
share the vacuum, compression law and normalized two-point function. -/
theorem Compression.rigid (h : Compression p q k ρ) (pos : 0 < ρ) (upper : ρ ≤ 1)
    (s : Sectors q a b) (test : Tests p q k ρ (a+b)) : ρ = 1 := by
  apply s.rigid pos upper
  have gram : ∀ i j, inner ℂ (k (p.probe i)) (k (p.probe j)) =
      inner ℂ (q.probe i) (q.probe j) :=
    fun i j ↦ (k.inner_map_map _ _).trans (probeGram h.two i j)
  apply normTransfer gram (s.total _)
  rintro (f|⟨f,g⟩) <;> rw [← inner_conj_symm (a+b), ← inner_conj_symm (a + ρ⁻¹ • b)]
  · exact congrArg _ (h.single pos s test f)
  · exact congrArg _ (h.pair pos s test f g)

end AreaAlgebra.CurrentSector
