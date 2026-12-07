import FanoThreefolds

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
universe u

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

namespace FanoThreefolds.PanelE.GenusFive
attribute [local instance] MvPolynomial.gradedAlgebra PanelG.RegularCut.cutBaseInvertible
example : ModelStatement.{u} := modelStatement_proved
example : ExpandedModelStatement.{u} := modelStatement_proved

example : ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (i : Y ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 7) K)) [IsClosedImmersion i]
    (q r t : MvPolynomial.homogeneousSubmodule (Fin 7) K 2),
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin 7) K) [q.val,r.val,t.val] →
    i.ker = zeroScheme (AlgebraicGeometry.Proj (polyGrading K 6)) (twistingSheaf (polyGrading K 6) 2) (degreeSection (polyGrading K 6) 2 q) ⊔
            zeroScheme (AlgebraicGeometry.Proj (polyGrading K 6)) (twistingSheaf (polyGrading K 6) 2) (degreeSection (polyGrading K 6) 2 r) ⊔
            zeroScheme (AlgebraicGeometry.Proj (polyGrading K 6)) (twistingSheaf (polyGrading K 6) 2) (degreeSection (polyGrading K 6) 2 t) →
    Smooth (i ≫ projToSpecCoeff K 6) →
    let p := i ≫ projToSpecCoeff K 6
    let L := (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading K 6) 1)
    let W := Scheme.Hom.relativeDifferentialForms p 3
    let B := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatIsSheaf W
    IsProjectiveVariety K p ∧ Smooth p ∧ IsIntegral Y ∧
      ∃ (d : topologicalKrullDim Y = 3) (_ : IsProper p) (_ : Stacks.Ample.IsInvertibleModule Y L)
        (_ : Stacks.Ample.IsInvertibleModule Y W) (line : Stacks.Ample.IsInvertibleModule Y B),
        Nonempty (W ≅ (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading K 6) (-1))) ∧
        Nonempty (B ≅ L) ∧ Scheme.Modules.IsAmple Y L ∧ Scheme.Modules.IsAmple Y B ∧
        intersectionNumber K p (𝟙 Y) 3 d.le (fun _ : Fin 3 => L) = 8 ∧
        intersectionNumber K p (𝟙 Y) 3 d.le (fun _ : Fin 3 => B) = 8 ∧
        (∀ z : ℤ, intersectionNumber K p (𝟙 Y) 3 d.le (fun _ : Fin 3 => B) = 2*z-2 ↔ z = 5) ∧
        Module.finrank K ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appLE ⊤ ⊤ (by simp)).hom).obj
          ((_root_.SheafOfModules.evaluation Y.ringCatSheaf (op (⊤ : Y.Opens))).obj L)) = 7 ∧
        Function.Bijective (pullbackGlobalSections i (twistingSheaf (polyGrading K 6) 1)) ∧
        ∃ h : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf L,
          Function.Bijective (fun n : ℤ => n • Y.picardClass L h) ∧
          (Module.rank ℝ (MMP.Mori.OneCycle ℝ p ⧸ MMP.Mori.OneCycle.numericallyTrivial p)).toENat = 1 ∧
          IsGreatest {r : ℤ | 0 < r ∧ ∃ T : Y.picardGroup, Y.picardClass B
            ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ B).2 line) = r • T} 1 := modelStatement_proved
end FanoThreefolds.PanelE.GenusFive

namespace FanoThreefolds.PanelE.GenusFive.Family
attribute [local instance] MvPolynomial.gradedAlgebra PanelG.RegularCut.cutBaseInvertible
example : LocusStatement.{u} := locusStatement_proved
example : ExpandedLocusStatement.{u} := locusStatement_proved

example : Fintype.card ↥(Finset.finsuppAntidiag (Finset.univ : Finset (Fin 7)) 2) = 28 ∧
  Fintype.card (Fin 3 × ↥(Finset.finsuppAntidiag (Finset.univ : Finset (Fin 7)) 2)) = 84 ∧
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ U : (Spec (.of (MvPolynomial (Fin 3 × Exponents 2) k))).Opens,
      (∃ a b c : MvPolynomial.homogeneousSubmodule (Fin 7) k 2,
        (∀ j : Fin 3, (![a,b,c] j).val = ∑ i : Fin 7,
          MvPolynomial.C ((i.val : k)^j.val) * (MvPolynomial.X i)^2) ∧
        (Spec.map (CommRingCat.ofHom (specialize k a b c))) (IsLocalRing.closedPoint k) ∈ U) ∧
      IsProper (((universalIdeal k).subschemeι ≫ projToSpecCoeff (Coeff k) 6) ∣_ U) ∧
      SmoothOfRelativeDimension 3 (((universalIdeal k).subschemeι ≫ projToSpecCoeff (Coeff k) 6) ∣_ U) ∧
      ∀ (E : Type u) [Field E] [Algebra k E] (a b c : MvPolynomial.homogeneousSubmodule (Fin 7) E 2),
        let J := PanelG.RegularCut.equationIdeal a ⊔ PanelG.RegularCut.equationIdeal b ⊔ PanelG.RegularCut.equationIdeal c
        let p := Spec.map (CommRingCat.ofHom (specialize k a b c))
        (p ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Coeff k))) = Spec.map (CommRingCat.ofHom (algebraMap k E)) ∧
          ∃ f : J.subscheme ⟶ (universalIdeal k).subscheme,
            IsPullback f (J.subschemeι ≫ projToSpecCoeff E 6)
              ((universalIdeal k).subschemeι ≫ projToSpecCoeff (Coeff k) 6) p ∧
            f ≫ (universalIdeal k).subschemeι = J.subschemeι ≫ ambientMap k a b c ∧
            Nonempty ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback (universalIdeal k).subschemeι).obj
              (twistingSheaf (polyGrading (Coeff k) 6) 1)) ≅
              (Scheme.Modules.pullback J.subschemeι).obj (twistingSheaf (polyGrading E 6) 1))) ∧
        (p (IsLocalRing.closedPoint E) ∈ U →
          RingTheory.Sequence.IsRegular (MvPolynomial (Fin 7) E) [a.val,b.val,c.val] ∧ Nonempty J.subscheme ∧
          SmoothOfRelativeDimension 3 (J.subschemeι ≫ projToSpecCoeff E 6) ∧
          ∀ [IsAlgClosed E], ExpandedModelConclusion J.subschemeι) := locusStatement_proved
end FanoThreefolds.PanelE.GenusFive.Family

#print axioms FanoThreefolds.PanelE.GenusFive.RegularTriple
#print axioms FanoThreefolds.PanelE.GenusFive.tripleIdeal
#print axioms FanoThreefolds.PanelE.GenusFive.ModelConclusion
#print axioms FanoThreefolds.PanelE.GenusFive.ModelStatement
#print axioms FanoThreefolds.PanelE.GenusFive.ExpandedModelConclusion
#print axioms FanoThreefolds.PanelE.GenusFive.ExpandedModelStatement
#print axioms FanoThreefolds.PanelE.GenusFive.quadricList
#print axioms FanoThreefolds.PanelE.GenusFive.tripleIdeal_as_sup
#print axioms FanoThreefolds.PanelE.GenusFive.modelTower
#print axioms FanoThreefolds.PanelE.GenusFive.modelCanonicalCube
#print axioms FanoThreefolds.PanelE.GenusFive.cutCohom
#print axioms FanoThreefolds.PanelE.GenusFive.towerVanish
#print axioms FanoThreefolds.PanelE.GenusFive.restrictionViaIso
#print axioms FanoThreefolds.PanelE.GenusFive.restrictionComp
#print axioms FanoThreefolds.PanelE.GenusFive.towerSections
#print axioms FanoThreefolds.PanelE.GenusFive.modelSections
#print axioms FanoThreefolds.PanelE.GenusFive.towerRelativeDimension
#print axioms FanoThreefolds.PanelE.GenusFive.towerConnected
#print axioms FanoThreefolds.PanelE.GenusFive.modelGeometry
#print axioms FanoThreefolds.PanelE.GenusFive.modelHyperplaneRank
#print axioms FanoThreefolds.PanelE.GenusFive.towerRegularImmersion
#print axioms FanoThreefolds.PanelE.GenusFive.towerStalks
#print axioms FanoThreefolds.PanelE.GenusFive.towerSerre
#print axioms FanoThreefolds.PanelE.GenusFive.regularInCodimension_of_embedded_threefold
#print axioms FanoThreefolds.PanelE.GenusFive.regularAlongCartier
#print axioms FanoThreefolds.PanelE.GenusFive.prefixTwistAmple
#print axioms FanoThreefolds.PanelE.GenusFive.prefixVanishing
#print axioms FanoThreefolds.PanelE.GenusFive.prefixPicardStep
#print axioms FanoThreefolds.PanelE.GenusFive.towerPicard
#print axioms FanoThreefolds.PanelE.GenusFive.modelPicardRestriction
#print axioms FanoThreefolds.PanelE.GenusFive.hyperplanePicard_of_nonzero_cube
#print axioms FanoThreefolds.PanelE.GenusFive.modelStatement_proved
#print axioms FanoThreefolds.PanelE.GenusFive.Family.Exponents
#print axioms FanoThreefolds.PanelE.GenusFive.Family.Index
#print axioms FanoThreefolds.PanelE.GenusFive.Family.Coeff
#print axioms FanoThreefolds.PanelE.GenusFive.Family.Space
#print axioms FanoThreefolds.PanelE.GenusFive.Family.universalForm
#print axioms FanoThreefolds.PanelE.GenusFive.Family.ringEquationIdeal
#print axioms FanoThreefolds.PanelE.GenusFive.Family.universalIdeal
#print axioms FanoThreefolds.PanelE.GenusFive.Family.structureMap
#print axioms FanoThreefolds.PanelE.GenusFive.Family.familyMap
#print axioms FanoThreefolds.PanelE.GenusFive.Family.equationAt
#print axioms FanoThreefolds.PanelE.GenusFive.Family.specialize
#print axioms FanoThreefolds.PanelE.GenusFive.Family.point
#print axioms FanoThreefolds.PanelE.GenusFive.Family.ambientMap
#print axioms FanoThreefolds.PanelE.GenusFive.Family.FiberComparison
#print axioms FanoThreefolds.PanelE.GenusFive.Family.LocusStatement
#print axioms FanoThreefolds.PanelE.GenusFive.Family.ExpandedLocusStatement
#print axioms FanoThreefolds.PanelE.GenusFive.smooth_quotient_of_jacobian_minors
#print axioms FanoThreefolds.PanelE.GenusFive.threeQuadrics_minor_coordinates
#print axioms FanoThreefolds.PanelE.GenusFive.Family.coefficient_counts
#print axioms FanoThreefolds.PanelE.GenusFive.Family.specialize_form
#print axioms FanoThreefolds.PanelE.GenusFive.Family.specialize_forms
#print axioms FanoThreefolds.PanelE.GenusFive.Family.comap_ringEquationIdeal
#print axioms FanoThreefolds.PanelE.GenusFive.Family.familyFiberComparison
#print axioms FanoThreefolds.PanelE.GenusFive.Family.mapEquation
#print axioms FanoThreefolds.PanelE.GenusFive.Family.relativeAmbientSquare
#print axioms FanoThreefolds.PanelE.GenusFive.Family.ambientTriple
#print axioms FanoThreefolds.PanelE.GenusFive.Family.tripleProjection
#print axioms FanoThreefolds.PanelE.GenusFive.Family.tripleProjection_proper
#print axioms FanoThreefolds.PanelE.GenusFive.Family.tripleProjection_lfp
#print axioms FanoThreefolds.PanelE.GenusFive.Family.tripleBaseChange
#print axioms FanoThreefolds.PanelE.GenusFive.weakPair_of_multiples
#print axioms FanoThreefolds.PanelE.GenusFive.weakTriple_of_eliminants
#print axioms FanoThreefolds.PanelE.GenusFive.elimLinear
#print axioms FanoThreefolds.PanelE.GenusFive.quarticEliminant
#print axioms FanoThreefolds.PanelE.GenusFive.mk_dvd_quarticEliminant
#print axioms FanoThreefolds.PanelE.GenusFive.eliminant
#print axioms FanoThreefolds.PanelE.GenusFive.regularCoefficient
#print axioms FanoThreefolds.PanelE.GenusFive.regularTriple_of_regularCoefficient_ne_zero
#print axioms FanoThreefolds.PanelE.GenusFive.finSucc_map_coeffs
#print axioms FanoThreefolds.PanelE.GenusFive.eliminant_map
#print axioms FanoThreefolds.PanelE.GenusFive.regularCoefficient_map
#print axioms FanoThreefolds.PanelE.GenusFive.Family.triple_chartKernel
#print axioms FanoThreefolds.PanelE.GenusFive.Family.triple_smooth_of_chart_quotients
#print axioms FanoThreefolds.PanelE.GenusFive.exampleForm
#print axioms FanoThreefolds.PanelE.GenusFive.exampleEquations
#print axioms FanoThreefolds.PanelE.GenusFive.example_smooth
#print axioms FanoThreefolds.PanelE.GenusFive.example_regularCoefficient_ne_zero
#print axioms FanoThreefolds.PanelE.GenusFive.Family.flat_relativeDimension_of_regularCoefficient_unit
#print axioms FanoThreefolds.PanelE.GenusFive.Family.smoothDimension_good
#print axioms FanoThreefolds.PanelE.GenusFive.Family.denominator
#print axioms FanoThreefolds.PanelE.GenusFive.Family.ChartRing
#print axioms FanoThreefolds.PanelE.GenusFive.Family.chartMap
#print axioms FanoThreefolds.PanelE.GenusFive.Family.chartEquation
#print axioms FanoThreefolds.PanelE.GenusFive.Family.chartProjection
#print axioms FanoThreefolds.PanelE.GenusFive.Family.chartSmoothOpen
#print axioms FanoThreefolds.PanelE.GenusFive.Family.goodOpen
#print axioms FanoThreefolds.PanelE.GenusFive.Family.chartUnit
#print axioms FanoThreefolds.PanelE.GenusFive.Family.goodOpen_relativeSmooth
#print axioms FanoThreefolds.PanelE.GenusFive.Family.specialized_denominator
#print axioms FanoThreefolds.PanelE.GenusFive.Family.point_mem_iff
#print axioms FanoThreefolds.PanelE.GenusFive.Family.regularTriple_of_mem_goodOpen
#print axioms FanoThreefolds.PanelE.GenusFive.Family.smooth_of_mem_goodOpen
#print axioms FanoThreefolds.PanelE.GenusFive.Family.example_mem_goodOpen
#print axioms FanoThreefolds.PanelE.GenusFive.Family.locusStatement_proved
