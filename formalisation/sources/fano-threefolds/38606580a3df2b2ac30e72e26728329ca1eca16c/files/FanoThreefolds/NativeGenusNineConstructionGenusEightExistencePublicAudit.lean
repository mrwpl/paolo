import FanoThreefolds

/-! Public client checks for the genus-eight existence result integrated by the
genus-nine coordinator. Both coefficient specializations use the original parameter scheme. -/

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE.Claude20261209.GenusEight

example : GenusEightExistenceStatement.{u} := genusEightExistenceStatement_proved.{u}
example : ExpandedGenusEightExistenceStatement.{u} := genusEightExistenceStatement_proved.{u}

example :
    Fintype.card (Fin 5 × Fin 15) = 75 ∧
    ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
      ∃ U : (Spec (.of (MvPolynomial (Fin 5 × Fin 15) k))).Opens,
        (∃ L : Fin 5 → polyGrading k 14 1,
          (Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k k)
            (fun e : Fin 5 × Fin 15 => (L e.1).val.coeff (Finsupp.single e.2 1)))))
            (IsLocalRing.closedPoint k) ∈ U) ∧
        ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] [Algebra k K]
          (L : Fin 5 → polyGrading K 14 1),
          (Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k K)
            (fun e : Fin 5 × Fin 15 => (L e.1).val.coeff (Finsupp.single e.2 1)))))
            (IsLocalRing.closedPoint K) ∈ U →
          LinearIndependent K L ∧
          Nonempty (FanoThreefolds.PanelE.API20261208.GenusEight.sectionIdeal K L).subscheme ∧
          topologicalKrullDim (FanoThreefolds.PanelE.API20261208.GenusEight.sectionIdeal K L).subscheme = 3 ∧
          SmoothOfRelativeDimension 3
            ((FanoThreefolds.PanelE.API20261208.GenusEight.sectionIdeal K L).subschemeι ≫
              projToSpecCoeff K 14) ∧
          FanoThreefolds.PanelE.API20261208.GenusEight.ModelConclusion
            (FanoThreefolds.PanelE.API20261208.GenusEight.sectionIdeal K L).subschemeι :=
  genusEightExistenceStatement_proved.{u}

#print axioms FanoThreefolds.PanelE.Claude20261209.GenusEight.genusEightExistenceStatement_proved

end FanoThreefolds.PanelE.Claude20261209.GenusEight
