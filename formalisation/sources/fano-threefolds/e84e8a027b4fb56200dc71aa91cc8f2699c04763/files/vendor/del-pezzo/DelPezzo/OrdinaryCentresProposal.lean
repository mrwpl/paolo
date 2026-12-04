import DelPezzo.Definitions
import DelPezzo.QuadricToPlaneProposal
import MMP.AlgebraicGeometry.Singularities.LogResolution.Basic
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.ModifyingLocalRings.PointBlowupSequence

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ResolutionOfSurfaces (FactorsAsPointBlowups)

universe u
namespace DelPezzo

/-- The morphism exhibits its source over its target as the blowup of a reduced finite
union of distinct closed points. The empty finset is allowed. -/
def IsBlowupOfFiniteClosedPoints {X P : Scheme.{u}} (π : X ⟶ P) : Prop :=
  ∃ (S : Finset P) (hc : IsClosed (S : Set P)),
    (∀ p ∈ S, IsClosed ({p} : Set P)) ∧
    let I := Scheme.IdealSheafData.vanishingIdeal (⟨(S : Set P), hc⟩ : Closeds P)
    ∃ e : X ≅ blowUp I, e.hom ≫ blowUpToBase I = π

/-- Mark any step in any factorisation of π. The prefix ends at W and its composite
is g. The suffix h starts on X and ends at the blowup at w. The marked centre avoids
the exceptional locus on W of the entire prefix. Both end identifications are over
their respective targets. -/
def CentresAvoidExceptionalLoci {X P : Scheme.{u}} (π : X ⟶ P) : Prop :=
  ∀ (W : Scheme.{u}) (g : W ⟶ P), FactorsAsPointBlowups P Set.univ W g →
    ∀ (w : W) (hw : IsClosed ({w} : Set W)),
    let I := quadricPointIdeal w hw
    ∀ h : X ⟶ blowUp I, FactorsAsPointBlowups (blowUp I) Set.univ X h →
      h ≫ blowUpToBase I ≫ g = π → w ∉ MMP.Intersection.exceptionalLocus g

/-- Book Lemma 2.15 for the supplied birational plane morphism over the original field. -/
def OrdinaryCentresStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Scheme.{u}) (sX : X ⟶ Spec (.of k)) (hX : IsSmoothProjectiveIntegralSurface sX),
    letI : AlgebraicGeometry.IsProjectiveVariety k sX := hX.1
    letI : Smooth sX := hX.2.1
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
    letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field sX)
    letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
    HasAmpleAnticanonicalDivisor sX →
    ∀ π : X ⟶ AlgebraicGeometry.Proj (polyGrading k 2), MMP.Mori.IsBirationalMorphism π →
      π ≫ projToSpecCoeff k 2 = sX → IsBlowupOfFiniteClosedPoints π

/-- The universal assertion about a marked centre of any finite point factorisation
of the given plane morphism in book Lemma 2.15. -/
def NoInfinitelyNearCentresStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Scheme.{u}) (sX : X ⟶ Spec (.of k)) (hX : IsSmoothProjectiveIntegralSurface sX),
    letI : AlgebraicGeometry.IsProjectiveVariety k sX := hX.1
    letI : Smooth sX := hX.2.1
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
    letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field sX)
    letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
    HasAmpleAnticanonicalDivisor sX →
    ∀ π : X ⟶ AlgebraicGeometry.Proj (polyGrading k 2), MMP.Mori.IsBirationalMorphism π →
      π ≫ projToSpecCoeff k 2 = sX → CentresAvoidExceptionalLoci π

end DelPezzo
