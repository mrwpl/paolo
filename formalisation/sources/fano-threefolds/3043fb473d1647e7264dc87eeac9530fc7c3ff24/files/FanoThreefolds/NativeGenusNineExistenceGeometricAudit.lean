import FanoThreefolds.NativeGenusNineExistenceGeometricLocus

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.GenusNine.Existence
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The geometric open in coefficient coordinates, before the construction
theorem identifies the polarization, Picard group and intersection numbers. -/
theorem coefficientOpen_geometry_expanded (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ U : (Spec (.of (MvPolynomial (Fin 3 × Fin 14) k))).Opens,
      (∃ L : Fin 3 → polyGrading k 13 1,
        (Spec.map (CommRingCat.ofHom (eval₂Hom (algebraMap k k) (fun p : Fin 3 × Fin 14 =>
          (L p.1).val.coeff (Finsupp.single p.2 1))))) (IsLocalRing.closedPoint k) ∈ U) ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (L : Fin 3 → polyGrading K 13 1),
        (Spec.map (CommRingCat.ofHom (eval₂Hom (algebraMap k K) (fun p : Fin 3 × Fin 14 =>
          (L p.1).val.coeff (Finsupp.single p.2 1))))) (IsLocalRing.closedPoint K) ∈ U →
        let I := (Grassmannian.pluckerMap.{u} 3 6).ker.comap (toOrderedPlucker K) ⊔
          ⨆ i : Fin 3, hyperplaneIdeal K (L i)
        LinearIndependent K L ∧ Nonempty I.subscheme ∧ topologicalKrullDim I.subscheme = 3 ∧
          SmoothOfRelativeDimension 3 (I.subschemeι ≫ projToSpecCoeff K 13) :=
  ⟨coefficientOpen k, coefficientOpen_geometry k⟩

#check coefficientOpen_geometry_expanded.{u}
#print axioms coefficientOpen_geometry
#print axioms coefficientOpen_geometry_expanded

end FanoThreefolds.PanelE.GenusNine.Existence
