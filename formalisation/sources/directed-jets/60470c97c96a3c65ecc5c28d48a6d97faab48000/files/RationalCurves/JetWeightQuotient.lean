import RationalCurves.FreeChartAlgebra
import RationalCurves.GradedSubstitution
import RationalCurves.JetScale
import RationalCurves.WeightedPolynomialBasis
import RationalCurves.WeightedMonomialLimit
import Mathlib.LinearAlgebra.Isomorphisms

/-! Restrict to the genuine weight summands and take their quotients
by the intersection with the jet ideal. -/

open MvPolynomial
universe u
namespace RationalCurves.Jets
noncomputable section
set_option maxHeartbeats 700000

variable {K D : Type u} {I U : Type} {A J : Type*} [Field K] [CommRing D] [Fintype I]
  {k e : ℕ} {F : Family K D I A J e}

abbrev Piece (k : ℕ) (I D : Type*) [CommRing D] (m : ℕ) :=
  weightedHomogeneousSubmodule D (wt : Fin k × I → ℕ) m

def Family.relations (F : Family K D I A J e) (k m : ℕ) :
    Submodule D (Piece k I D m) :=
  ((F.ideal k).restrictScalars D).comap (Piece k I D m).subtype

abbrev Family.functions (F : Family K D I A J e) (k m : ℕ) :=
  Piece k I D m ⧸ F.relations k m

variable {Q : I → Trunc (Parameters k U D) (k+1)}
  (hg : Graded wt wt (tupleMap Q).toRingHom) (m : ℕ)

def restriction (hg : Graded wt wt (tupleMap Q).toRingHom) (m : ℕ) :
    Piece k I D m →ₗ[D] Piece k U D m :=
  ((tupleMap Q).toLinearMap.comp (Piece k I D m).subtype).codRestrict _
    fun p => hg.image p.property

namespace Family.IsChart
variable (h : F.IsChart Q)

include h in
theorem exact_piece : LinearMap.ker (restriction hg m) = F.relations k m := by
  ext p
  rw [LinearMap.mem_ker,Subtype.ext_iff]
  change tupleMap Q p.val = 0 ↔ p.val ∈ F.ideal k
  rw [← h.kernel,RingHom.mem_ker]
  rfl

include h in
theorem onto : Function.Surjective (restriction hg m) := by
  intro p
  obtain ⟨q,hq,e⟩ := hg.preimage h.surjective p.property
  exact ⟨⟨q,hq⟩,Subtype.ext e⟩

def pieceEquiv (h : F.IsChart Q) :
    F.functions k m ≃ₗ[D] Piece k U D m :=
  (Submodule.quotEquivOfEq _ _ (h.exact_piece hg m).symm).trans
    ((restriction hg m).quotKerEquivOfSurjective (h.onto hg m))

theorem piece_mk (h : F.IsChart Q) (p : Piece k I D m) :
    h.pieceEquiv hg m ((F.relations k m).mkQ p) = restriction hg m p := rfl

variable {r : ℕ} {x : I → Trunc (Parameters k (Fin r) D) (k+1)}

def pieceBasis [NeZero k] (h : F.IsChart x) (g : Graded wt wt (tupleMap x).toRingHom) :
    Module.Basis ((Weights.jet k).Mon r m) D (F.functions k m) :=
  ((Weights.jet k).monomialBasis D r m).map (h.pieceEquiv g m).symm

theorem rank [NeZero k] [Nontrivial D] (h : F.IsChart x)
    (g : Graded wt wt (tupleMap x).toRingHom) :
    Module.finrank D (F.functions k m) = (Weights.jet k).count r m :=
  Module.finrank_eq_card_basis (h.pieceBasis m g)

end Family.IsChart
end
end RationalCurves.Jets
