import FanoThreefolds.PanelGRankOneTarget

open AlgebraicGeometry CategoryTheory MonoidalCategory
universe u
namespace FanoThreefolds.PanelG.API20261207

/-- Actual positive-degree structure-sheaf cohomology of a smooth Fano threefold.
No rank-one, exact-index or supplied-model hypothesis is added. -/
def FanoStructureSheafVanishingStatement : Prop :=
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
      Subsingleton (cohomologyOverField k s (SheafOfModules.unit X.ringCatSheaf) q)

def ExpandedFanoStructureSheafVanishingStatement : Prop :=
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
      Subsingleton (cohomologyOverField k s (SheafOfModules.unit X.ringCatSheaf) q)

example : FanoStructureSheafVanishingStatement.{u} =
    ExpandedFanoStructureSheafVanishingStatement.{u} := rfl
end FanoThreefolds.PanelG.API20261207
