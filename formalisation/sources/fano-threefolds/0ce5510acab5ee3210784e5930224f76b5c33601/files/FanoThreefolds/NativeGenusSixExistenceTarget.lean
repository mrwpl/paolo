import FanoThreefolds.NativeGenusSixExistenceModel

open AlgebraicGeometry CategoryTheory
universe u

namespace FanoThreefolds.PanelE.GenusSix.Existence

/-- Nonempty opens for ordinary and special Gushel–Mukai threefolds, each with
a rational coefficient tuple over the original field. Every geometric tuple
in the corresponding open gives the indicated vertex position and all the
invariants of the actual smooth threefold in the cone. -/
def GenusSixExistenceStatement : Prop :=
  Fintype.card (Index 11) = 99 ∧ Fintype.card (Index 10) = 96 ∧
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ (U : (Space k 11).Opens) (V : (Space k 10).Opens),
      (∃ a : Index 11 → k, coefficientPoint k a (IsLocalRing.closedPoint k) ∈ U) ∧
      (∃ b : Index 10 → k, coefficientPoint k b (IsLocalRing.closedPoint k) ∈ V) ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] [Algebra k K],
        (∀ a : Index 11 → K, coefficientPoint k a (IsLocalRing.closedPoint K) ∈ U →
          let L := rows a id
          (∃ i : Fin 3, (L i).val.coeff (Finsupp.single 0 1) ≠ 0) ∧
          Vertex.point K ∉ (linearIdeal L).support ∧ FibreConclusion L (quadric a)) ∧
        (∀ b : Index 10 → K, coefficientPoint k b (IsLocalRing.closedPoint K) ∈ V →
          let L := rows b Fin.succ
          let F := quadric b
          (∀ i : Fin 3, (L i).val.coeff (Finsupp.single 0 1) = 0) ∧
          Vertex.point K ∈ (linearIdeal L).support ∧
          F.val.coeff (Finsupp.single 0 2) ≠ 0 ∧ FibreConclusion L F)

end FanoThreefolds.PanelE.GenusSix.Existence
