import FanoThreefolds.NativeGenusEightRecognitionTarget
import FanoThreefolds.PanelGRegularCutTarget

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
universe u
namespace FanoThreefolds.PanelE.GenusEightRecognition
open API20261208.GenusEight
attribute [local instance] MvPolynomial.gradedAlgebra PanelG.RegularCut.cutBaseInvertible

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
/-- Literal test on the input scheme, with the full image ideal in the
increasing-pair coordinates 01,02,03,04,05,12,13,14,15,23,24,25,34,35,45. -/
def ExpandedGenusEightRecognitionStatement : Prop :=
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
    (Module.finrank K (globalSectionsOverField K p M) : ℤ) - 2 = 8 →
    let Q : Fin 15 → polyGrading K 14 2 :=
      ![threeTermQuadric K 0 9 1 6 2 5, threeTermQuadric K 0 10 1 7 3 5,
        threeTermQuadric K 0 11 1 8 4 5, threeTermQuadric K 0 12 2 7 3 6,
        threeTermQuadric K 0 13 2 8 4 6, threeTermQuadric K 0 14 3 8 4 7,
        threeTermQuadric K 1 12 2 10 3 9, threeTermQuadric K 1 13 2 11 4 9,
        threeTermQuadric K 1 14 3 11 4 10, threeTermQuadric K 2 14 3 13 4 12,
        threeTermQuadric K 5 12 6 10 7 9, threeTermQuadric K 5 13 6 11 8 9,
        threeTermQuadric K 5 14 7 11 8 10, threeTermQuadric K 6 14 7 13 8 12,
        threeTermQuadric K 9 14 10 13 11 12]
    ∃ (f : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 9))
      (e : AlgebraicGeometry.Proj (polyGrading K 9) ⟶ AlgebraicGeometry.Proj (polyGrading K 14))
      (g : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 14))
      (B : Fin 5 → polyGrading K 14 1),
      IsClosedImmersion f ∧
      (f ≫ projToSpecCoeff K 9 = p ∧
       Nonempty ((Scheme.Modules.pullback f).obj (twistingSheaf (polyGrading K 9) 1) ≅ M) ∧
       Function.Bijective (pullbackSectionTop f (twistingSheaf (polyGrading K 9) 1))) ∧
      LinearIndependent K B ∧
      (IsClosedImmersion e ∧ e ≫ projToSpecCoeff K 14 = projToSpecCoeff K 9 ∧
       e.ker = (⨆ t, zeroScheme (AlgebraicGeometry.Proj (polyGrading K 14)) (twistingSheaf (polyGrading K 14) 1)
         (degreeSection (polyGrading K 14) 1 (B t))) ∧
       Nonempty ((Scheme.Modules.pullback e).obj (twistingSheaf (polyGrading K 14) 1) ≅
         twistingSheaf (polyGrading K 9) 1)) ∧ f ≫ e = g ∧
      IsClosedImmersion g ∧ g ≫ projToSpecCoeff K 14 = p ∧
      g.ker = (⨆ t, zeroScheme (AlgebraicGeometry.Proj (polyGrading K 14)) (twistingSheaf (polyGrading K 14) 2)
          (degreeSection (polyGrading K 14) 2 (Q t))) ⊔
        (⨆ t, zeroScheme (AlgebraicGeometry.Proj (polyGrading K 14)) (twistingSheaf (polyGrading K 14) 1)
          (degreeSection (polyGrading K 14) 1 (B t))) ∧
      g.ker = (Frame.immersion K).ker ⊔ e.ker ∧
      Nonempty ((Scheme.Modules.pullback g).obj (twistingSheaf (polyGrading K 14) 1) ≅ M) ∧
      Function.Surjective (pullbackSectionTop g (twistingSheaf (polyGrading K 14) 1)) ∧
      ∀ F : polyGrading K 14 1,
        pullbackSectionTop g (twistingSheaf (polyGrading K 14) 1)
          (degreeSection (polyGrading K 14) 1 F) = 0 ↔ F ∈ Submodule.span K (Set.range B)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
theorem genusEightRecognition_contract_eq :
    GenusEightRecognitionStatement.{u} = ExpandedGenusEightRecognitionStatement.{u} := rfl

#check GenusEightRecognitionStatement.{u}
#check ExpandedGenusEightRecognitionStatement.{u}
#print axioms genusEightRecognition_contract_eq

end FanoThreefolds.PanelE.GenusEightRecognition
