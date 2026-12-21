import FanoThreefolds.NativeGenusSevenRecognitionTarget
import FanoThreefolds.PanelGRegularCutTarget

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u
namespace FanoThreefolds.PanelE.GenusSevenRecognition

attribute [local instance] MvPolynomial.gradedAlgebra PanelG.RegularCut.cutBaseInvertible

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
/-- The intrinsic conditions, the complete system and both ideal equalities
with the ten signed Cartan quadrics and seven linear equations written out. -/
def ExpandedGenusSevenRecognitionStatement : Prop :=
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
    (Module.finrank K (globalSectionsOverField K p M) : ℤ) - 2 = 7 →
    let q (i j : Fin 16) : polyGrading K 15 2 :=
      ⟨MvPolynomial.X i * MvPolynomial.X j,
        (MvPolynomial.isHomogeneous_X K i).mul (MvPolynomial.isHomogeneous_X K j)⟩
    let equations : Fin 10 → polyGrading K 15 2 :=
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
    let S : (AlgebraicGeometry.Proj (polyGrading K 15)).IdealSheafData :=
      ⨆ i : Fin 10, zeroScheme (AlgebraicGeometry.Proj (polyGrading K 15))
        (twistingSheaf (polyGrading K 15) 2) (degreeSection (polyGrading K 15) 2 (equations i))
    ∃ (f : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 8))
      (e : AlgebraicGeometry.Proj (polyGrading K 8) ⟶ AlgebraicGeometry.Proj (polyGrading K 15))
      (g : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 15))
      (B : Fin 7 → polyGrading K 15 1),
      IsClosedImmersion f ∧
      (f ≫ projToSpecCoeff K 8 = p ∧
       Nonempty ((Scheme.Modules.pullback f).obj (twistingSheaf (polyGrading K 8) 1) ≅ M) ∧
       Function.Bijective (pullbackSectionTop f (twistingSheaf (polyGrading K 8) 1))) ∧
      LinearIndependent K B ∧
      (IsClosedImmersion e ∧ e ≫ projToSpecCoeff K 15 = projToSpecCoeff K 8 ∧
       e.ker = (⨆ t : Fin 7, zeroScheme (AlgebraicGeometry.Proj (polyGrading K 15))
         (twistingSheaf (polyGrading K 15) 1) (degreeSection (polyGrading K 15) 1 (B t))) ∧
       Nonempty ((Scheme.Modules.pullback e).obj (twistingSheaf (polyGrading K 15) 1) ≅
         twistingSheaf (polyGrading K 8) 1)) ∧ f ≫ e = g ∧
      IsClosedImmersion g ∧ g ≫ projToSpecCoeff K 15 = p ∧
      g.ker = S ⊔ (⨆ t : Fin 7, zeroScheme (AlgebraicGeometry.Proj (polyGrading K 15))
        (twistingSheaf (polyGrading K 15) 1) (degreeSection (polyGrading K 15) 1 (B t))) ∧
      g.ker = S ⊔ e.ker ∧
      Nonempty ((Scheme.Modules.pullback g).obj (twistingSheaf (polyGrading K 15) 1) ≅ M) ∧
      Function.Surjective (pullbackSectionTop g (twistingSheaf (polyGrading K 15) 1)) ∧
      ∀ F : polyGrading K 15 1,
        pullbackSectionTop g (twistingSheaf (polyGrading K 15) 1)
          (degreeSection (polyGrading K 15) 1 F) = 0 ↔ F ∈ Submodule.span K (Set.range B)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
theorem genusSevenRecognition_contract_eq :
    GenusSevenRecognitionStatement.{u} = ExpandedGenusSevenRecognitionStatement.{u} := rfl

#check GenusSevenRecognitionStatement.{u}
#check ExpandedGenusSevenRecognitionStatement.{u}
#print axioms genusSevenRecognition_contract_eq

end FanoThreefolds.PanelE.GenusSevenRecognition
