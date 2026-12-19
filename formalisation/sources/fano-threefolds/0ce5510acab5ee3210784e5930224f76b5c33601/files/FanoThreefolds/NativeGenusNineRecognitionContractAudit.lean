import FanoThreefolds.NativeGenusNineRecognitionTarget
import FanoThreefolds.PanelGRegularCutTarget

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
universe u
namespace FanoThreefolds.PanelE.GenusNineRecognition

attribute [local instance] MvPolynomial.gradedAlgebra PanelG.RegularCut.cutBaseInvertible
attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
/-- The complete system on the given scheme, the three linear equations and the
native Grassmannian ideal pulled back along the ordered primitive coordinates. -/
def ExpandedGenusNineRecognitionStatement : Prop :=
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
    (Module.finrank K (globalSectionsOverField K p M) : ℤ) - 2 = 9 →
    ∃ (f : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 10))
      (e : AlgebraicGeometry.Proj (polyGrading K 10) ⟶ AlgebraicGeometry.Proj (polyGrading K 13))
      (g : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 13))
      (B : Fin 3 → polyGrading K 13 1),
      IsClosedImmersion f ∧
      (f ≫ projToSpecCoeff K 10 = p ∧
       Nonempty ((Scheme.Modules.pullback f).obj (twistingSheaf (polyGrading K 10) 1) ≅ M) ∧
       Function.Bijective (pullbackSectionTop f (twistingSheaf (polyGrading K 10) 1))) ∧
      LinearIndependent K B ∧
      (IsClosedImmersion e ∧ e ≫ projToSpecCoeff K 13 = projToSpecCoeff K 10 ∧
       e.ker = (⨆ t : Fin 3, zeroScheme (AlgebraicGeometry.Proj (polyGrading K 13))
         (twistingSheaf (polyGrading K 13) 1) (degreeSection (polyGrading K 13) 1 (B t))) ∧
       Nonempty ((Scheme.Modules.pullback e).obj (twistingSheaf (polyGrading K 13) 1) ≅
         twistingSheaf (polyGrading K 10) 1)) ∧ f ≫ e = g ∧
      IsClosedImmersion g ∧ g ≫ projToSpecCoeff K 13 = p ∧
      g.ker = (Grassmannian.pluckerMap.{u} 3 6).ker.comap (GenusNine.toOrderedPlucker K) ⊔
        (⨆ t : Fin 3, zeroScheme (AlgebraicGeometry.Proj (polyGrading K 13))
          (twistingSheaf (polyGrading K 13) 1) (degreeSection (polyGrading K 13) 1 (B t))) ∧
      g.ker = (Grassmannian.pluckerMap.{u} 3 6).ker.comap
        ((polynomialComparison K 13).iso.inv ≫
          projectiveSpaceOver.toIntegralAtUniverse 13 (Spec (.of K)) ≫
          GenusNine.primitiveEmbedding (ULift.{u} ℤ)) ⊔ e.ker ∧
      Nonempty ((Scheme.Modules.pullback g).obj (twistingSheaf (polyGrading K 13) 1) ≅ M) ∧
      Function.Surjective (pullbackSectionTop g (twistingSheaf (polyGrading K 13) 1)) ∧
      ∀ F : polyGrading K 13 1,
        pullbackSectionTop g (twistingSheaf (polyGrading K 13) 1)
          (degreeSection (polyGrading K 13) 1 F) = 0 ↔ F ∈ Submodule.span K (Set.range B)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
theorem genusNineRecognition_contract_eq :
    GenusNineRecognitionStatement.{u} = ExpandedGenusNineRecognitionStatement.{u} := rfl

#check GenusNineRecognitionStatement.{u}
#check ExpandedGenusNineRecognitionStatement.{u}
#print axioms genusNineRecognition_contract_eq

end FanoThreefolds.PanelE.GenusNineRecognition
