import AreaAlgebra.CurrentImplementation

/-!
# Lemma 48 on the positive-momentum occupation space

The ambient current is constructed, including its normalization,
invariant domain and norm estimate. The remaining inputs are the
physical translation representation and its energy, the Weyl
implementation, the half-line nets and one stress derivative. None
of the inputs is a statement about a compressed current.
-/

open Filter Topology Real
open scoped SchwartzMap ContDiff
namespace AreaAlgebra.CurrentPhysical
open CurrentFock CurrentMomentum CurrentTests CurrentRestriction CurrentModel CurrentNet
open CurrentOperator CurrentInvariant CurrentSmooth CurrentQuadrature CurrentImplementation
open CurrentParticle CurrentPacket
open CurrentLemma (P onSector)
noncomputable section

variable {ι K S T : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {b : Basis ι} {j : K →ₗᵢ[ℂ] Space ι} {u : Affine b j}
  {k : Kinetic b.b u.flow} {w : Weyl u k}

/-- The tangent of one stress unitary. Its pair need not be a finite
sum and the derivative is taken in Hilbert norm only. -/
structure Stress (b : Basis ι) (j : K →ₗᵢ[ℂ] Space ι) where
  coupling : ℝ
  positive : 0 < coupling
  f : Line
  nonzero : f ≠ 0
  pair : Space ι
  shape : Pair pair
  orbit : ℝ → K
  start : j (orbit 0) = embed ι (state 0)
  derivative : HasDerivAt (fun t ↦ j (orbit t))
    (pair + one b.b ((Complex.I * (coupling : ℂ) / (2 * π)) • current (d f))) 0

variable (l : Lines w.action S T) (s : Stress b j)

def Stress.tangent (s : Stress b j) : Tangent b.b j where
  f := s.f
  nonzero := s.nonzero
  z := Complex.I * (s.coupling : ℂ) / (2 * π)
  signal := div_ne_zero (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr s.positive.ne'))
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  a := s.pair
  pair := s.shape
  orbit t := j (s.orbit t)
  fixed t := onSector j _
  derivative := s.derivative

theorem Stress.base (s : Stress b j) (u : Affine b j) : u.stable.cut u.Ω = u.Ω := by
  apply Subtype.ext
  change P j (embed ι (state 0)) = _
  rw [← s.start, onSector, s.start]
  rfl

def localData := CurrentNet.restricted w.action l u.stable (s.base u) w.translation_form

def identification : Identification (localData l s) where
  test := b.g
  vacuum := congrArg Subtype.val (s.base u)
  smooth x := (coordinates w.domain).domain (into j (smooth u.flow) x)
  create f x := by
    let y := into j (smooth u.flow) x
    have hc := (coordinates w.domain).creator f y
    have he := congrArg (P j) hc
    change P j (embed ι (C f ⟨y.1,(coordinates w.domain).domain y⟩)) =
      j ((CurrentModes.smear (u.stable.field w.domain.J) (b.g f) x).1)
    exact he.trans (congrArg (fun z : sector j (smooth u.flow) ↦ j z.1)
      (u.stable.smear w.domain.J (b.g f) x).symm)

include l s

/-- All positive-momentum packets are retained. -/
theorem projection (v : Particle) : P j (one b.b v) = one b.b v :=
  CurrentDirect.projection (free b.b (identification l s)) u.group.affine
    (CurrentModel.witness b.b s.tangent) v

/-- The assertion of Lemma 48 for the constructed real current,
including real Schwartz tests. -/
theorem compression (f : 𝓢(ℝ,ℝ)) :
    P j (w.domain.J f u.Ω).1 = (w.domain.J f u.Ω).1 := by
  rw [(coordinates w.domain).vacuum (Ω := u.Ω) rfl]
  exact projection l s _

theorem packet (f : Line) : P j (one b.b (current f)) = one b.b (current f) :=
  CurrentModel.compression b.b u.group (identification l s) s.tangent f

/-- Stress cyclicity on the full ambient space, the first assertion
of Corollary 49. -/
theorem cyclic : P j = 1 :=
  CurrentModel.cyclic b.b u.group (identification l s) s.tangent

theorem onto : Function.Surjective j := by
  intro x
  exact ⟨j.toContinuousLinearMap.adjoint x, DFunLike.congr_fun (cyclic l s) x⟩

end
end AreaAlgebra.CurrentPhysical
