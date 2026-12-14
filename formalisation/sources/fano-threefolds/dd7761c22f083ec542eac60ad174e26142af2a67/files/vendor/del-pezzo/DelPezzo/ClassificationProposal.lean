import DelPezzo.BlowupCriterionProposal
import DelPezzo.PlaneModelProposal

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace DelPezzo

/-- A presentation over the original field by the blowup of a reduced finite set
of at most eight distinct ordinary plane points satisfying Definition 2.16. -/
def IsGeneralPositionPlaneBlowupOver {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (S : Finset (AlgebraicGeometry.Proj (polyGrading k 2))) : Prop :=
  S.card ≤ 8 ∧ PlaneGeneralPosition k S ∧
  ∃ hp : ∀ p ∈ S, IsClosed ({p} : Set (AlgebraicGeometry.Proj (polyGrading k 2))),
    let I := OrdinaryCentres.finiteIdeal S (OrdinaryCentres.closed_finset S hp)
    ∃ e : X ≅ blowUp I, e.hom ≫ blowUpToBase I ≫ projToSpecCoeff k 2 = s

/-- Occurrence of an integer as the intrinsic canonical self-intersection on an
actual smooth projective integral del Pezzo surface over this particular field. -/
def DelPezzoDegreeOccurs (k : Type u) [Field k] (d : ℤ) : Prop :=
  ∃ (X : Scheme.{u}) (s : X ⟶ Spec (.of k)),
    IsSmoothProjectiveIntegralSurface s ∧ IntrinsicAnticanonicalAmple s ∧ CanonicalSquareIs s d

/-- Book Theorem 2.19. Every presentation gives its displayed square. Each
degree in the integer interval is realised over the same ground field. -/
def ClassificationStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    (∀ (X : Scheme.{u}) (s : X ⟶ Spec (.of k)) (hX : IsSmoothProjectiveIntegralSurface s),
      letI : IsProjectiveVariety k s := hX.1
      letI : Smooth s := hX.2.1
      letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
      letI : IsNormal X := isNormal_of_isRegular _ (isRegular_of_smooth_over_field s)
      letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
      (HasAmpleAnticanonicalDivisor s ↔
        IsSplitQuadricOver s ∨ ∃ S, IsGeneralPositionPlaneBlowupOver s S) ∧
      (IsSplitQuadricOver s → CanonicalSquareIs s 8) ∧
      (∀ S, IsGeneralPositionPlaneBlowupOver s S → CanonicalSquareIs s (9 - (S.card : ℤ)))) ∧
    ∀ d : ℤ, DelPezzoDegreeOccurs k d ↔ 1 ≤ d ∧ d ≤ 9

end DelPezzo
