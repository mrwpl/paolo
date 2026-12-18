import FanoThreefolds.NativeGenusTenRecognitionTarget
import FanoThreefolds.PanelGRegularCutTarget

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
universe u
namespace FanoThreefolds.PanelE.GenusTenRecognition

attribute [local instance] MvPolynomial.gradedAlgebra PanelG.RegularCut.cutBaseInvertible

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
/-- The complete system on the given scheme, the two linear equations
and the 35 Pfaffians of the explicit split adjoint skew matrix. -/
def ExpandedGenusTenRecognitionStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (p : Y ⟶ Spec (.of K)) [IsProjectiveVariety K p] [Smooth p]
    (h : topologicalKrullDim Y = 3),
    let M := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms p 3)
    letI m : Stacks.Ample.IsInvertibleModule Y M := PanelG.threefoldAnticanonicalInvertible p h
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ M).2 m
    Scheme.Modules.IsAmple Y M →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ p ⧸ MMP.Mori.OneCycle.numericallyTrivial p)).toENat = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ D : Y.picardGroup, Y.picardClass M a = r • D} 1 →
    (Module.finrank K (globalSectionsOverField K p M) : ℤ) - 2 = 10 →
    let z : Fin 14 → polyGrading K 13 1 :=
      fun t => ⟨MvPolynomial.X t, MvPolynomial.isHomogeneous_X K t⟩
    let matrix : Fin 7 → Fin 7 → polyGrading K 13 1 :=
      ![![0, -z 9, z 10, -z 11, z 6, -z 7, z 8],
        ![z 9, 0, z 8, z 7, z 12, z 0, z 1],
        ![-z 10, -z 8, 0, z 6, z 2, z 13, z 3],
        ![z 11, -z 7, -z 6, 0, z 4, z 5, -(z 12 + z 13)],
        ![-z 6, -z 12, -z 2, -z 4, 0, z 11, z 10],
        ![z 7, -z 0, -z 13, -z 5, -z 11, 0, z 9],
        ![-z 8, -z 1, -z 3, z 12 + z 13, -z 10, -z 9, 0]]
    let product (u v : polyGrading K 13 1) : polyGrading K 13 2 :=
      ⟨u.val * v.val, u.property.mul v.property⟩
    let pf (a b c d : Fin 7) :=
      product (matrix a b) (matrix c d) - product (matrix a c) (matrix b d) + product (matrix a d) (matrix b c)
    let equations : Fin 35 → polyGrading K 13 2 :=
      ![pf 0 1 2 3, pf 0 1 2 4, pf 0 1 2 5, pf 0 1 2 6, pf 0 1 3 4,
        pf 0 1 3 5, pf 0 1 3 6, pf 0 1 4 5, pf 0 1 4 6, pf 0 1 5 6,
        pf 0 2 3 4, pf 0 2 3 5, pf 0 2 3 6, pf 0 2 4 5, pf 0 2 4 6,
        pf 0 2 5 6, pf 0 3 4 5, pf 0 3 4 6, pf 0 3 5 6, pf 0 4 5 6,
        pf 1 2 3 4, pf 1 2 3 5, pf 1 2 3 6, pf 1 2 4 5, pf 1 2 4 6,
        pf 1 2 5 6, pf 1 3 4 5, pf 1 3 4 6, pf 1 3 5 6, pf 1 4 5 6,
        pf 2 3 4 5, pf 2 3 4 6, pf 2 3 5 6, pf 2 4 5 6, pf 3 4 5 6]
    let adj : (AlgebraicGeometry.Proj (polyGrading K 13)).IdealSheafData :=
      ⨆ t : Fin 35, zeroScheme (AlgebraicGeometry.Proj (polyGrading K 13))
        (twistingSheaf (polyGrading K 13) 2) (degreeSection (polyGrading K 13) 2 (equations t))
    ∃ (f : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 11))
      (e : AlgebraicGeometry.Proj (polyGrading K 11) ⟶ AlgebraicGeometry.Proj (polyGrading K 13))
      (g : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 13))
      (B : Fin 2 → polyGrading K 13 1),
      IsClosedImmersion f ∧
      (f ≫ projToSpecCoeff K 11 = p ∧
       Nonempty ((Scheme.Modules.pullback f).obj (twistingSheaf (polyGrading K 11) 1) ≅ M) ∧
       Function.Bijective (pullbackSectionTop f (twistingSheaf (polyGrading K 11) 1))) ∧
      LinearIndependent K B ∧
      (IsClosedImmersion e ∧ e ≫ projToSpecCoeff K 13 = projToSpecCoeff K 11 ∧
       e.ker = (⨆ t : Fin 2, zeroScheme (AlgebraicGeometry.Proj (polyGrading K 13))
         (twistingSheaf (polyGrading K 13) 1) (degreeSection (polyGrading K 13) 1 (B t))) ∧
       Nonempty ((Scheme.Modules.pullback e).obj (twistingSheaf (polyGrading K 13) 1) ≅
         twistingSheaf (polyGrading K 11) 1)) ∧ f ≫ e = g ∧
      IsClosedImmersion g ∧ g ≫ projToSpecCoeff K 13 = p ∧
      g.ker = adj ⊔
        (⨆ t : Fin 2, zeroScheme (AlgebraicGeometry.Proj (polyGrading K 13))
          (twistingSheaf (polyGrading K 13) 1) (degreeSection (polyGrading K 13) 1 (B t))) ∧
      g.ker = adj ⊔ e.ker ∧
      Nonempty ((Scheme.Modules.pullback g).obj (twistingSheaf (polyGrading K 13) 1) ≅ M) ∧
      Function.Surjective (pullbackSectionTop g (twistingSheaf (polyGrading K 13) 1)) ∧
      ∀ F : polyGrading K 13 1,
        pullbackSectionTop g (twistingSheaf (polyGrading K 13) 1)
          (degreeSection (polyGrading K 13) 1 F) = 0 ↔ F ∈ Submodule.span K (Set.range B)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
theorem genusTenRecognition_contract_eq :
    GenusTenRecognitionStatement.{u} = ExpandedGenusTenRecognitionStatement.{u} := rfl

#check GenusTenRecognitionStatement.{u}
#check ExpandedGenusTenRecognitionStatement.{u}
#print axioms genusTenRecognition_contract_eq

end FanoThreefolds.PanelE.GenusTenRecognition
