import FanoThreefolds.NativeGenusTwelveExistenceModel

open AlgebraicGeometry CategoryTheory
universe u
namespace FanoThreefolds.PanelE.GenusTwelve.Existence

/-- A coefficient open with an original-field rational point. Every geometric
tuple in it defines a nondegenerate net and a smooth polarized genus-twelve
common isotropic threefold. -/
def GenusTwelveExistenceStatement : Prop :=
  Fintype.card Index = 63 ∧
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ U : (Space k).Opens,
      (∃ a : Index → k, coefficientPoint k a (IsLocalRing.closedPoint k) ∈ U) ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] [Algebra k K] (a : Index → K),
        coefficientPoint k a (IsLocalRing.closedPoint K) ∈ U → FibreConclusion (netOf a)

end FanoThreefolds.PanelE.GenusTwelve.Existence
