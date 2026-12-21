import FanoThreefolds.NativeRankOneExhaustionTarget
import FanoThreefolds.NativeIndexOneRecognitionContractAudit

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelB

universe u
namespace FanoThreefolds.PanelF.RankOneExhaustion

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/- Write out the maps, twists and equations for the high indices and the
five del Pezzo degrees. For index one use the ten equation-level expansions
from the independent genus audit, each on the same f. No named model
predicate, exact-index hypothesis or conditional recognition theorem occurs
on the right side of the comparison. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
def ExpandedRankOneExhaustionStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (f : Y ⟶ Spec (.of K)) [IsProjectiveVariety K f] [Smooth f]
    (dim : topologicalKrullDim Y = 3),
    let M := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms f 3)
    letI inv : Stacks.Ample.IsInvertibleModule Y M := PanelG.threefoldAnticanonicalInvertible f dim
    let i := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ M).2 inv
    Scheme.Modules.IsAmple Y M →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ f ⧸ MMP.Mori.OneCycle.numericallyTrivial f)).toENat = 1 →
    ∃ m : ℤ, 1 ≤ m ∧ m ≤ 4 ∧
      IsGreatest {j : ℤ | 0 < j ∧ ∃ c : Y.picardGroup, Y.picardClass M i = j • c} m ∧
      ∃ (L : Y.Modules) (line : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L),
        letI := line.toAlgebraicGeometry
        Scheme.Modules.IsAmple Y L ∧
        Function.Bijective (fun z : ℤ => z • Y.picardClass L line) ∧
        Nonempty (M ≅ Stacks.SheafOfModules.schemeTensorPower Y L line m) ∧
        ((m = 4 ∧ ∃ e : Y ≅ AlgebraicGeometry.Proj (polyGrading K 3),
          e.hom ≫ projToSpecCoeff K 3 = f ∧
          Nonempty ((Scheme.Modules.pullback e.hom).obj (twistingSheaf (polyGrading K 3) 1) ≅ L)) ∨
         (m = 3 ∧ ∃ Q : polyGrading K 4 2, (Q : MvPolynomial (Fin 5) K) ≠ 0 ∧
          letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
            (polyGrading K 4) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading K 4) (2 : ℤ)
          let D := zeroScheme (AlgebraicGeometry.Proj (polyGrading K 4))
            (twistingSheaf (polyGrading K 4) (2 : ℤ)) (degreeSection (polyGrading K 4) 2 Q)
          Smooth (D.subschemeι ≫ projToSpecCoeff K 4) ∧
          ∃ e : Y ≅ D.subscheme, e.hom ≫ D.subschemeι ≫ projToSpecCoeff K 4 = f ∧
            Nonempty ((Scheme.Modules.pullback (e.hom ≫ D.subschemeι)).obj
              (twistingSheaf (polyGrading K 4) 1) ≅ L)) ∨
         (m = 2 ∧ Nonempty (M ≅ Stacks.SheafOfModules.schemeTensor Y L L) ∧
          let n := intersectionNumber K f (𝟙 Y) 3 dim.le (fun _ : Fin 3 => L)
          ((n = 1 ∧ ∃ W : DegreeOne.SexticEquation K,
            (W.polynomial.coeff (Finsupp.single (3 : Fin 5) 3) ≠ 0 ∧
             W.polynomial.coeff (Finsupp.single (4 : Fin 5) 2) ≠ 0 ∧ Smooth W.toSpec) ∧
            ∃ e : Y ≅ W.model, e.hom ≫ W.toSpec = f ∧
              Nonempty ((Scheme.Modules.pullback e.hom).obj (twistingSheaf W.grading 1) ≅ L)) ∨
           (n = 2 ∧ ∃ g : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 3),
            (g ≫ projToSpecCoeff K 3 = f ∧
             Nonempty ((Scheme.Modules.pullback g).obj (twistingSheaf (polyGrading K 3) 1) ≅ L) ∧
             Function.Bijective (pullbackSectionTop g (twistingSheaf (polyGrading K 3) 1)) ∧
             IsFinite g ∧ Flat g ∧ Stacks.Morphisms.IsFiniteLocallyFreeOfRank g 2) ∧
            ∃ Q : polyGrading K 3 4, Q.val ≠ 0 ∧
              Smooth ((doubleSolidQuarticIdeal Q).subschemeι ≫ projToSpecCoeff K 3) ∧
              MMP.Mori.zeroSchemeIdeal (doubleSolidTwist K (-2)) 2 (doubleSolidQuarticPairing Q) = doubleSolidQuarticIdeal Q ∧
              (∃ i : doubleSolidTwist K (-2) ⟶
                  (Scheme.Modules.pushforward g).obj (_root_.SheafOfModules.unit Y.ringCatSheaf),
                (∀ U : (DoubleSolidBase K).Opens, Function.Bijective
                  (fun z : Γ(DoubleSolidBase K, U) × Γ(doubleSolidTwist K (-2), U) =>
                    g.app U z.1 + oddFunction g i U z.2)) ∧
                ∀ (U : (DoubleSolidBase K).Opens) (x y : Γ(doubleSolidTwist K (-2), U)),
                  oddFunction g i U x * oddFunction g i U y =
                    g.app U (doubleSolidOddProduct Q U x y)) ∧
              ∃ e : Y ≅ QuarticDoubleCover Q, e.hom ≫ quarticDoubleProjection Q = g) ∨
           (n = 3 ∧ ∃ j : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 4), IsClosedImmersion j ∧
             j ≫ projToSpecCoeff K 4 = f ∧
             Nonempty ((Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading K 4) 1) ≅ L) ∧
             ∃ F : polyGrading K 4 3, F.val ≠ 0 ∧ j.ker = cubicIdeal K F) ∨
           (n = 4 ∧ ∃ j : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 5), IsClosedImmersion j ∧
             j ≫ projToSpecCoeff K 5 = f ∧
             Nonempty ((Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading K 5) 1) ≅ L) ∧
             Function.Bijective (pullbackSectionTop j (twistingSheaf (polyGrading K 5) 1)) ∧
             ∃ Q R : polyGrading K 5 2, RingTheory.Sequence.IsRegular (MvPolynomial (Fin 6) K) [Q.1,R.1] ∧
               j.ker = quadricIdeal K Q ⊔ quadricIdeal K R) ∨
           (n = 5 ∧ ∃ j : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 9), IsClosedImmersion j ∧
             j ≫ projToSpecCoeff K 9 = f ∧
             Nonempty ((Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading K 9) 1) ≅ L) ∧
             ∃ a : Fin 3 → polyGrading K 9 1, LinearIndependent K a ∧
               j.ker = (⨆ i : Fin 5, formIdeal K 2 (pluckerQuadrics K i)) ⊔ ⨆ i : Fin 3, formIdeal K 1 (a i)))) ∨
         (m = 1 ∧ L = M ∧
          let d : ℤ := (Module.finrank K (globalSectionsOverField K f M) : ℤ) - 2
          Function.Bijective (fun z : ℤ => z • Y.picardClass M i) ∧
          FiniteDimensional K (globalSectionsOverField K f M) ∧
          intersectionNumber K f (𝟙 Y) 3 dim.le (fun _ : Fin 3 => M) = 2 * d - 2 ∧
          (Module.finrank K (globalSectionsOverField K f M) : ℤ) = d + 2 ∧
          2 ≤ d ∧ d ≤ 12 ∧ d ≠ 11 ∧
          (d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 12) ∧
          ((d = 2 ∧ PanelE.IndexOneRecognition.Geometry.genusTwo f) ∨
           (d = 3 ∧ PanelE.IndexOneRecognition.Geometry.genusThree f) ∨
           (d = 4 ∧ PanelE.IndexOneRecognition.Geometry.genusFour f) ∨
           (d = 5 ∧ PanelE.IndexOneRecognition.Geometry.genusFive f) ∨
           (d = 6 ∧ PanelE.IndexOneRecognition.Geometry.genusSix f) ∨
           (d = 7 ∧ PanelE.IndexOneRecognition.Geometry.genusSeven f) ∨
           (d = 8 ∧ PanelE.IndexOneRecognition.Geometry.genusEight f) ∨
           (d = 9 ∧ PanelE.IndexOneRecognition.Geometry.genusNine f) ∨
           (d = 10 ∧ PanelE.IndexOneRecognition.Geometry.genusTen f) ∨
           (d = 12 ∧ PanelE.IndexOneRecognition.Geometry.genusTwelve f))))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem rankOneExhaustion_contract_eq :
    RankOneExhaustionStatement.{u} = ExpandedRankOneExhaustionStatement.{u} := rfl

#check RankOneExhaustionStatement.{u}
#check ExpandedRankOneExhaustionStatement.{u}
#print axioms rankOneExhaustion_contract_eq

end FanoThreefolds.PanelF.RankOneExhaustion
