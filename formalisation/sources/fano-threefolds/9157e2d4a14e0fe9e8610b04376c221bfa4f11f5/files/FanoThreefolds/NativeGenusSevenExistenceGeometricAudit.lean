import FanoThreefolds.NativeGenusSevenExistenceGeometricLocus

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE.GenusSeven.Existence
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The original-field tuple and every field-valued fibre of the coefficient open,
with the ten signed half-spin equations and the seven supplied hyperplanes displayed. -/
theorem coefficientOpen_geometry_expanded (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ U : (Spec (.of (MvPolynomial (Fin 7 × Fin 16) k))).Opens,
      (∃ L : Fin 7 → polyGrading k 15 1,
        (Spec.map (CommRingCat.ofHom (eval₂Hom (algebraMap k k) (fun a : Fin 7 × Fin 16 =>
          (L a.1).val.coeff (Finsupp.single a.2 1))))) (IsLocalRing.closedPoint k) ∈ U) ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (L : Fin 7 → polyGrading K 15 1),
        (Spec.map (CommRingCat.ofHom (eval₂Hom (algebraMap k K) (fun a : Fin 7 × Fin 16 =>
          (L a.1).val.coeff (Finsupp.single a.2 1))))) (IsLocalRing.closedPoint K) ∈ U →
        let q : Fin 16 → Fin 16 → polyGrading K 15 2 := fun i j =>
          ⟨X i * X j, (isHomogeneous_X K i).mul (isHomogeneous_X K j)⟩
        let F : Fin 10 → polyGrading K 15 2 :=
          ![q 0 11 - (q 5 10 - q 6 9 + q 7 8),
            q 0 12 + (q 2 10 - q 3 9 + q 4 8),
            q 0 13 - (q 1 10 - q 3 7 + q 4 6),
            q 0 14 + (q 1 9 - q 2 7 + q 4 5),
            q 0 15 - (q 1 8 - q 2 6 + q 3 5),
            q 1 12 + q 2 13 + q 3 14 + q 4 15,
            -(q 1 11) + q 5 13 + q 6 14 + q 7 15,
            -(q 2 11) - q 5 12 + q 8 14 + q 9 15,
            -(q 3 11) - q 6 12 - q 8 13 + q 10 15,
            -(q 4 11) - q 7 12 - q 9 13 - q 10 14]
        let I := (⨆ a : Fin 10, PanelG.RegularCut.equationIdeal (F a)) ⊔
          ⨆ b : Fin 7, PanelG.RegularCut.equationIdeal (L b)
        LinearIndependent K L ∧ Nonempty I.subscheme ∧ topologicalKrullDim I.subscheme = 3 ∧
          SmoothOfRelativeDimension 3 (I.subschemeι ≫ projToSpecCoeff K 15) :=
  ⟨coefficientOpen k, coefficientOpen_geometry k⟩

#check coefficientOpen_geometry.{u}
#check coefficientOpen_geometry_expanded.{u}
#print axioms coefficientOpen_geometry
#print axioms coefficientOpen_geometry_expanded
#print axioms fibre_cartesian

end FanoThreefolds.PanelE.GenusSeven.Existence
