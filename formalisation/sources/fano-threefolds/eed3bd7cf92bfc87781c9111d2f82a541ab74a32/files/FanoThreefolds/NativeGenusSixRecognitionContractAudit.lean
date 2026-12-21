import FanoThreefolds.NativeGenusSixRecognitionTarget
import FanoThreefolds.PanelGRegularCutTarget

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
universe u
namespace FanoThreefolds.PanelE.GenusSixRecognition

attribute [local instance] MvPolynomial.gradedAlgebra PanelG.RegularCut.cutBaseInvertible
  FanoThreefolds.recognitionDivisorInvertible

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
/-- The intrinsic input, the complete system, the five signed Plücker quadrics
with a free vertex variable, the three linear equations and the quadratic
section on their common plane, with both possible positions of the vertex. -/
def ExpandedGenusSixRecognitionStatement : Prop :=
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
    (Module.finrank K (globalSectionsOverField K p M) : ℤ) - 2 = 6 →
    let pf (i j l n r t : Fin 10) : polyGrading K 9 2 :=
      ⟨MvPolynomial.X i * MvPolynomial.X j - MvPolynomial.X l * MvPolynomial.X n +
          MvPolynomial.X r * MvPolynomial.X t,
        (((MvPolynomial.isHomogeneous_X K i).mul (MvPolynomial.isHomogeneous_X K j)).sub
          ((MvPolynomial.isHomogeneous_X K l).mul (MvPolynomial.isHomogeneous_X K n))).add
          ((MvPolynomial.isHomogeneous_X K r).mul (MvPolynomial.isHomogeneous_X K t))⟩
    let relations : Fin 5 → polyGrading K 9 2 :=
      ![pf 0 7 1 5 2 4, pf 0 8 1 6 3 4, pf 0 9 2 6 3 5,
        pf 1 9 2 8 3 7, pf 4 9 5 8 6 7]
    let shifted (i : Fin 5) : polyGrading K 10 2 :=
      ⟨MvPolynomial.rename (Fin.succ : Fin 10 → Fin 11) (relations i).val,
        MvPolynomial.IsHomogeneous.rename_isHomogeneous (relations i).property⟩
    let cone : (AlgebraicGeometry.Proj (polyGrading K 10)).IdealSheafData :=
      ⨆ i : Fin 5, zeroScheme (AlgebraicGeometry.Proj (polyGrading K 10))
        (twistingSheaf (polyGrading K 10) 2) (degreeSection (polyGrading K 10) 2 (shifted i))
    let U : (AlgebraicGeometry.Proj (polyGrading K 10)).affineOpens :=
      ⟨Proj.basicOpen (polyGrading K 10) (MvPolynomial.X (0 : Fin 11)),
        Stacks.ProjectiveChart.isAffineOpen_basicOpen_X (R := K) (0 : Fin 11)⟩
    let origin : PrimeSpectrum (MvPolynomial (Fin 10) K) :=
      ⟨RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin 10) K →+* K),
        RingHom.ker_isPrime _⟩
    let chartMap : Spec (.of (MvPolynomial (Fin 10) K)) ⟶ AlgebraicGeometry.Proj (polyGrading K 10) :=
      Spec.map (Stacks.ProjectiveChart.sectionsChartEquiv K (0 : Fin 11)).toCommRingCatIso.inv ≫
        U.2.fromSpec
    let vertex : AlgebraicGeometry.Proj (polyGrading K 10) := chartMap origin
    ∃ (f : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 7))
      (e : AlgebraicGeometry.Proj (polyGrading K 7) ⟶ AlgebraicGeometry.Proj (polyGrading K 10))
      (g : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 10))
      (B : Fin 3 → polyGrading K 10 1) (Q : polyGrading K 10 2),
      let plane : (AlgebraicGeometry.Proj (polyGrading K 10)).IdealSheafData :=
        ⨆ t : Fin 3, zeroScheme (AlgebraicGeometry.Proj (polyGrading K 10))
          (twistingSheaf (polyGrading K 10) 1) (degreeSection (polyGrading K 10) 1 (B t))
      let degreeTwo : plane.subscheme.Modules :=
        (Scheme.Modules.pullback plane.subschemeι).obj (twistingSheaf (polyGrading K 10) 2)
      letI : Stacks.Ample.IsInvertibleModule plane.subscheme degreeTwo :=
        PanelG.RegularCut.cutTwistInvertible plane.subschemeι 2
      let q : Γ(degreeTwo, ⊤) := pullbackGlobalSections plane.subschemeι
        (twistingSheaf (polyGrading K 10) 2) (degreeSection (polyGrading K 10) 2 Q)
      let quad : plane.subscheme.IdealSheafData := zeroScheme plane.subscheme degreeTwo q
      let I : (AlgebraicGeometry.Proj (polyGrading K 10)).IdealSheafData :=
        cone ⊔ (quad.subschemeι ≫ plane.subschemeι).ker
      IsClosedImmersion f ∧
      (f ≫ projToSpecCoeff K 7 = p ∧
       Nonempty ((Scheme.Modules.pullback f).obj (twistingSheaf (polyGrading K 7) 1) ≅ M) ∧
       Function.Bijective (pullbackSectionTop f (twistingSheaf (polyGrading K 7) 1))) ∧
      LinearIndependent K B ∧
      (IsClosedImmersion e ∧ e ≫ projToSpecCoeff K 10 = projToSpecCoeff K 7 ∧
       e.ker = plane ∧ Nonempty ((Scheme.Modules.pullback e).obj
         (twistingSheaf (polyGrading K 10) 1) ≅ twistingSheaf (polyGrading K 7) 1)) ∧
      f ≫ e = g ∧ IsClosedImmersion g ∧ g ≫ projToSpecCoeff K 10 = p ∧
      g.ker = I ∧
      g.ker = cone ⊔ (e.ker ⊔ zeroScheme (AlgebraicGeometry.Proj (polyGrading K 10))
        (twistingSheaf (polyGrading K 10) 2) (degreeSection (polyGrading K 10) 2 Q)) ∧
      vertex ∉ Set.range g ∧
      (((∃ t : Fin 3, (B t).val.coeff (Finsupp.single 0 1) ≠ 0) ∧ vertex ∉ plane.support) ∨
       ((∀ t : Fin 3, (B t).val.coeff (Finsupp.single 0 1) = 0) ∧ vertex ∈ plane.support ∧
         Q.val.coeff (Finsupp.single 0 2) ≠ 0)) ∧
      (∃ z : Y ≅ I.subscheme, z.hom ≫ I.subschemeι = g ∧
        z.hom ≫ (I.subschemeι ≫ projToSpecCoeff K 10) = p ∧
        Nonempty ((Scheme.Modules.pullback z.hom).obj ((Scheme.Modules.pullback
          I.subschemeι).obj (twistingSheaf (polyGrading K 10) 1)) ≅
            (Scheme.Modules.pullback g).obj (twistingSheaf (polyGrading K 10) 1))) ∧
      Nonempty ((Scheme.Modules.pullback g).obj (twistingSheaf (polyGrading K 10) 1) ≅ M) ∧
      Function.Surjective (pullbackSectionTop g (twistingSheaf (polyGrading K 10) 1)) ∧
      ∀ T : polyGrading K 10 1,
        pullbackSectionTop g (twistingSheaf (polyGrading K 10) 1)
          (degreeSection (polyGrading K 10) 1 T) = 0 ↔ T ∈ Submodule.span K (Set.range B)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
theorem genusSixRecognition_contract_eq :
    GenusSixRecognitionStatement.{u} = ExpandedGenusSixRecognitionStatement.{u} := rfl

#check GenusSixRecognitionStatement.{u}
#check ExpandedGenusSixRecognitionStatement.{u}
#print axioms genusSixRecognition_contract_eq

end FanoThreefolds.PanelE.GenusSixRecognition
