import FanoThreefolds.NativeGenusTenExistenceModel

open AlgebraicGeometry CategoryTheory
universe u
namespace FanoThreefolds.PanelE.GenusTen.Existence

/-- A coefficient open of smooth genus-ten sections, with a point over the original
field and the full polarized statement for every geometric tuple on the open. -/
def GenusTenExistenceStatement : Prop :=
  Fintype.card Index = 28 ∧
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ U : (Space k).Opens,
      (∃ a : Index → k, coefficientPoint k a (IsLocalRing.closedPoint k) ∈ U) ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] [Algebra k K] (a : Index → K),
        coefficientPoint k a (IsLocalRing.closedPoint K) ∈ U → FibreConclusion (rows a)

end FanoThreefolds.PanelE.GenusTen.Existence
