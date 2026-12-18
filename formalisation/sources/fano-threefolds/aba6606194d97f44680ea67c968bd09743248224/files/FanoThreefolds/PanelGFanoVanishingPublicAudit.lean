import FanoThreefolds

open FanoThreefolds AlgebraicGeometry CategoryTheory MonoidalCategory
universe u
open FanoThreefolds.PanelG.API20261207

example : FanoStructureSheafVanishingStatement.{u} :=
  fanoStructureSheafVanishingStatement_proved

/-- Independently expanded original-field statement through the public root. -/
example :
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3),
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A :=
      FanoThreefolds.PanelG.threefoldAnticanonicalInvertible s dim
    letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property A :=
      (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A →
    ∀ q : ℕ, 0 < q →
      Subsingleton (cohomologyOverField k s (SheafOfModules.unit X.ringCatSheaf) q) :=
  fanoStructureSheafVanishingStatement_proved

#print axioms FanoThreefolds.PanelG.API20261207.fanoStructureSheafVanishingStatement_proved
