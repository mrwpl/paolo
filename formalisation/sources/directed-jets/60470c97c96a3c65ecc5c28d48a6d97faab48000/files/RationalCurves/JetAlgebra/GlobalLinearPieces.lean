import RationalCurves.JetAlgebra.GlobalJetCharts
import MiyaokaMori.Paper.S2WeightedJets.Jets.DeformedJetAlgebraFiberAtZero_LinearPieceDual
import MiyaokaMori.Paper.S2WeightedJets.Intersection.DeformedJetAlgebraFiberAtZero

/-! The first-order augmentation pieces and the actual augmentation Rees
fibre of our global jet algebra. The pinned comparison constructs these
from coefficient derivations modulo decomposables and from the powers of
the augmentation ideal. This is the algebra-of-jets step, independent of
the earlier bend-and-break endpoint or its Serre-vanishing argument.

The tangent bundle here is s* T of the actual closed cone over C. Its
comparison with `fullConeVectorBundle` and the matching coefficient-degree
formula are still separate obligations.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)

def globalConeTangent : C.toScheme.Modules :=
  coneTangentBundle (fullTwistedCone X C f).hom (fullConeSection X C f)
    (fullConeSection_over X C f)

theorem globalConeTangent_localFrames : ∀ x : C.toScheme,
    ∃ U : C.toScheme.Opens, x ∈ U ∧
      Nonempty ((globalConeTangent X C f).restrict U.ι ≅
        SheafOfModules.free (R := U.toScheme.ringCatSheaf)
          (ULift.{u} (Fin (fullJetDimension X + 1)))) := by
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := coneTangentBundle_exists_affine_frame (fullTwistedCone X C f).hom
    (fullConeSection X C f) (fullConeSection_over X C f) (fullConeSmoothOpen X C f)
    (fullConeSection_mem_smoothOpen X C f) (fullJetDimension X) x
  exact ⟨U.1, hx, ⟨(restrictFunctorIsoPullback U.1.ι).app _ ≪≫ e⟩⟩

def globalConeVectorBundle : VectorBundle C.toVariety where
  toModules := globalConeTangent X C f
  rank := fullJetDimension X + 1
  locallyFree := isLocallyFree_of_localFrames _ _ (globalConeTangent_localFrames X C f)
  isFiniteType := isFiniteType_of_localFrames _ _ (globalConeTangent_localFrames X C f)
  rankAtStalk_eq := rankAtStalk_eq_of_localFrames _ _ (globalConeTangent_localFrames X C f)

def fullLinearJetPiece (k : ℕ) (q : Fin k) : C.toScheme.Modules :=
  cokernel ((fullJetAlgebra X C f k).irrelevantPow 2 (q.val + 1)).2

theorem fullLinearJetPiece_cotangent (k : ℕ) (q : Fin k) :
    Nonempty (fullLinearJetPiece X C f k q ≅
      (Scheme.Modules.pullback (fullConeSection X C f)).obj (Omega (fullTwistedCone X C f).hom)) :=
  jetGradedAlgebra_linearPiece_iso_pullback_omega (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) (fullConeSmoothOpen X C f) (fullConeSection_mem_smoothOpen X C f)
    (fullJetDimension X) k q

theorem fullLinearJetPiece_dual (k : ℕ) (q : Fin k) :
    Nonempty (fullLinearJetPiece X C f k q ≅ dual (globalConeTangent X C f)) :=
  jetGradedAlgebra_linearPiece_iso_dual_of_smooth (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) (fullConeSmoothOpen X C f) (fullConeSection_mem_smoothOpen X C f)
    (fullJetDimension X) k q

/-- The zero fibre of the actual augmentation Rees construction is the
weighted symmetric algebra, with one cotangent block in each jet weight. -/
theorem fullAugmentationRees_zero [CharZero K] (k : ℕ) :
    Nonempty ((deformedJetAlgebra (fullTwistedCone X C f) (fullConeSection X C f)
      (fullConeSection_over X C f) k).restrictToLambda (0 : K) ≅
      (@Scheme.weightedSymAlgebra C.toScheme k (fun _ : Fin k => globalConeTangent X C f)
        (fun _ => (globalConeVectorBundle X C f).locallyFree)
        (fun _ => (globalConeVectorBundle X C f).isFiniteType))) :=
  deformedJetAlgebra_restrictToLambda_zero (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) (fullConeSmoothOpen X C f) (fullConeSection_mem_smoothOpen X C f)
    (fullJetDimension X) k (globalConeVectorBundle X C f) rfl ⟨Iso.refl _⟩
    (fullJetAlgebra_locallyWeightedPolynomial X C f k)

end
end RationalCurves.JetAlgebra
