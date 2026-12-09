import DelPezzo.ContractionProposal
import DelPezzo.PlaneModelProposal
import DelPezzo.QuadricToPlane

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

universe u

namespace DelPezzo

/-- A point blowdown to the split quadric gives a birational plane morphism over the original
field.  The centre on the quadric is the image of the point specified by the blowdown. -/
theorem hasBirationalPlaneMorphism_of_pointBlowdown_splitQuadric {k : Type u}
    [Field k] [IsAlgClosed k] [CharZero k] {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {D : X.IdealSheafData} {π : X ⟶ Y}
    (hπ : IsPointBlowdown sX sY D π) (hY : IsSplitQuadricOver sY) :
    HasBirationalPlaneMorphism sX := by
  obtain ⟨e, he⟩ := hY
  obtain ⟨hπS, _, _, _, y, hy, _, _, ⟨α, hα, _⟩, _⟩ := hπ
  let q := e.hom y
  have hq : IsClosed ({q} : Set _) := by
    simpa only [q, Set.image_singleton] using e.hom.isClosedMap ({y} : Set Y) hy
  obtain ⟨β, hβ⟩ := exists_quadricPointBlowup_iso_of_iso e y q hy hq rfl
  obtain ⟨φ, hφ, hbir, _⟩ := quadricToPlaneStatement_proved k q hq
  let α' : X ≅ blowUp (quadricPointIdeal y hy) := α
  let E := α' ≪≫ β
  let bY := blowUpToBase (quadricPointIdeal y hy)
  let bQ := blowUpToBase (quadricPointIdeal q hq)
  let l := projToSpecCoeff k 1
  let sQ := pullback.fst l l ≫ l
  have hα' : α'.hom ≫ bY = π := hα
  have hβ' : β.hom ≫ bQ = bY ≫ e.hom := hβ
  have hE : E.hom ≫ bQ = π ≫ e.hom := by
    calc
      (α'.hom ≫ β.hom) ≫ bQ = α'.hom ≫ β.hom ≫ bQ := Category.assoc _ _ _
      _ = α'.hom ≫ bY ≫ e.hom := congrArg (α'.hom ≫ ·) hβ'
      _ = (α'.hom ≫ bY) ≫ e.hom := (Category.assoc _ _ _).symm
      _ = π ≫ e.hom := congrArg (· ≫ e.hom) hα'
  have hφ' : φ ≫ projToSpecCoeff k 2 = bQ ≫ sQ := hφ
  have he' : e.hom ≫ sQ = sY := he
  refine ⟨E.hom ≫ φ, isBirationalMorphism_iso_hom_comp E φ hbir, ?_⟩
  calc
    (E.hom ≫ φ) ≫ projToSpecCoeff k 2 = E.hom ≫ bQ ≫ sQ :=
      (Category.assoc _ _ _).trans (congrArg (E.hom ≫ ·) hφ')
    _ = (π ≫ e.hom) ≫ sQ := by rw [← Category.assoc, hE]
    _ = π ≫ sY := by rw [Category.assoc, he']
    _ = sX := hπS

end DelPezzo
