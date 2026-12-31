import AreaAlgebra.CurrentCyclicity
import AreaAlgebra.CurrentCompression

/-!
# Single and pair probes in the compressed current argument

The common smooth domain may be an incomplete inner product space.
Only the contractions through four fields are needed. Neither cyclicity
of the projected current nor an irreducible current representation is used.
-/

open Filter Topology Set
namespace AreaAlgebra.CurrentPairs

variable {H F S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Ω : H}

/-- A commutator with its scalar part removed vanishes on the invariant
domain if its formal adjoint kills the vacuum and commutes there with
the exterior unitaries. Density is in Hilbert norm. -/
theorem exterior {R A : H → H} {U : S → H → H}
    (adj : ∀ x y, inner ℂ (R x) y = inner ℂ x (A y))
    (vac : A Ω = 0) (exterior : ∀ s, A (U s Ω) = U s (A Ω))
    (zero : ∀ s, U s 0 = 0)
    (total : Dense (↑(Submodule.span ℂ (range fun s ↦ U s Ω)) : Set H)) (x : H) :
    R x = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  refine CurrentCyclicity.orthogonalSpan ?_ (total (R x))
  rintro _ ⟨s,rfl⟩
  rw [adj, exterior, vac, zero, inner_zero_right]

variable {C A : F → Module.End ℂ H}

/-- The creation and annihilation identities imply the one-versus-two
orthogonality used in the stress norm comparison. -/
theorem orthogonal (vac : ∀ f, A f Ω = 0)
    (adj : ∀ f x y, inner ℂ (C f x) y = inner ℂ x (A f y))
    (ccr : ∀ f g v, A f (C g v) =
      C g (A f v) + inner ℂ (C f Ω) (C g Ω) • v)
    (f g k : F) : inner ℂ (C f Ω) (C g (C k Ω)) = 0 := by
  have hv (l : F) : inner ℂ Ω (C l Ω) = 0 := by
    rw [← inner_conj_symm, adj, vac, inner_zero_right, map_zero]
  rw [adj, ccr, ccr, vac, map_zero, zero_add, map_smul,
    inner_add_right, inner_smul_right, inner_smul_right, hv, hv, mul_zero, mul_zero, add_zero]

/-- Both contractions, including the exchange term. -/
theorem wick (vac : ∀ f, A f Ω = 0)
    (adj : ∀ f x y, inner ℂ (C f x) y = inner ℂ x (A f y))
    (ccr : ∀ f g v, A f (C g v) =
      C g (A f v) + inner ℂ (C f Ω) (C g Ω) • v)
    (f g k l : F) : inner ℂ (C f (C g Ω)) (C k (C l Ω)) =
      inner ℂ (C f Ω) (C k Ω) * inner ℂ (C g Ω) (C l Ω) +
      inner ℂ (C f Ω) (C l Ω) * inner ℂ (C g Ω) (C k Ω) := by
  rw [adj, ccr, ccr, vac, map_zero, zero_add, map_smul,
    inner_add_right, inner_smul_right, inner_smul_right, add_comm]

/-- Identification by first differences. q is the state difference
quotient, r its image by the annihilator, and v the other state or
one-current vector. Only the limits, not the operators, must be continuous. -/
theorem difference {q r v : ℕ → H} {d a b p : H}
    (hq : Tendsto q atTop (𝓝 d)) (hr : Tendsto r atTop (𝓝 a))
    (hv : Tendsto v atTop (𝓝 b))
    (adj : ∀ n, inner ℂ (r n) b = inner ℂ (q n) p) :
    Tendsto (fun n ↦ inner ℂ (r n) (v n)) atTop (𝓝 (inner ℂ d p)) := by
  have h := (hr.inner (tendsto_const_nhds (x := b))).congr' (Eventually.of_forall adj)
  rw [← tendsto_nhds_unique h (hq.inner tendsto_const_nhds)]
  exact hr.inner hv

/-- Pairings on dense probes fix the norm contribution of a candidate
projection, without requiring the whole stress vector to lie in the span. -/
theorem projection {t u : H} {D : Set H}
    (total : u ∈ closure (↑(Submodule.span ℂ D) : Set H))
    (pairings : ∀ x ∈ D, inner ℂ t x = inner ℂ u x) :
    inner ℂ u t = inner ℂ u u := by
  have he : inner ℂ (t - u) u = 0 := by
    apply CurrentCyclicity.orthogonalSpan _ total
    intro x hx
    rw [inner_sub_left, pairings x hx, sub_self]
  rw [inner_sub_left] at he
  rw [← inner_conj_symm, sub_eq_zero.mp he, inner_self_conj]

/-- Probes in two orthogonal sectors exhaust the norm when the single
term has the inverse compressed level and the pair term has charge one. -/
theorem fromProbes {t u v : H} {D B : Set H} {η t₀ N : ℝ}
    (hη : 0 < η) (hmax : η ≤ 1) (hl : 0 < t₀) (hN : 0 < N)
    (hu : u ∈ closure (↑(Submodule.span ℂ B) : Set H))
    (hv : v ∈ closure (↑(Submodule.span ℂ D) : Set H))
    (orth : ∀ x ∈ D, ∀ y ∈ B, inner ℂ x y = 0)
    (pair : ∀ y ∈ B, inner ℂ t y = inner ℂ u y)
    (single : ∀ x ∈ D, inner ℂ t x = inner ℂ v x)
    (un : ‖u‖^2 = N) (vn : ‖v‖^2 = 12*t₀^2*N/η)
    (tn : ‖t‖^2 = (1 + 12*t₀^2)*N) :
    η = 1 ∧ t = u + v := by
  have huv : inner ℂ u v = 0 := by
    apply CurrentCyclicity.orthogonalSpan _ hv
    intro x hx
    rw [← inner_conj_symm, CurrentCyclicity.orthogonalSpan (orth x hx) hu, map_zero]
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  refine CurrentCompression.saturation hη hmax hl hN ?_ ?_ ?_ un vn tn
  · rw [real_inner_eq_re_inner ℂ, huv, map_zero]
  · rw [real_inner_eq_re_inner ℂ, projection hu pair, inner_self_eq_norm_sq_to_K]
    simp [pow_two]
  · rw [real_inner_eq_re_inner ℂ, projection hv single, inner_self_eq_norm_sq_to_K]
    simp [pow_two]

/-- Finite prices bound the retained squared norm after normalization.
The assumption on component norms is the anchor calculation with the
unknown current level retained. -/
theorem retained {ι : Type*} {μ : ι → ℝ} {c η : ℝ} (s : Finset ι)
    (hc : 1 < c) (nonneg : ∀ i, 0 ≤ μ i)
    (components : HasSum μ (12 * η / (c - 1))) :
    (c - 1) * (c^2 / 12 * ∑ i ∈ s, μ i) / c^2 ≤ η := by
  have h := sum_le_hasSum s (fun i _ ↦ nonneg i) components
  have hpos : 0 < c := by linarith
  have h' := (le_div_iff₀ (sub_pos.mpr hc)).mp h
  calc
    _ = (∑ i ∈ s, μ i) * (c - 1) / 12 := by field_simp
    _ ≤ η := by linarith

end AreaAlgebra.CurrentPairs
