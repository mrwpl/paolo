import FanoThreefolds.NativeGenusTwelveRecognitionTarget
import FanoThreefolds.PanelGRegularCutTarget

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
universe u
namespace FanoThreefolds.PanelE.GenusTwelveRecognition

attribute [local instance] MvPolynomial.gradedAlgebra PanelG.RegularCut.cutBaseInvertible

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
/-- The intrinsic input, geometric rank test, ordered Plücker ideal, all
contractions, full linear kernel and polarized isomorphism written out. -/
def ExpandedGenusTwelveRecognitionStatement : Prop :=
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
    (Module.finrank K (globalSectionsOverField K p M) : ℤ) - 2 = 12 →
    let n := Grassmannian.pluckerDim 4 7
    let π := (Stacks.AlgebraicGeometry.ProjBaseChange.polynomialComparison K n).iso.inv ≫
      projectiveSpaceOver.toIntegralAtUniverse n (Spec (.of K))
    let G : (AlgebraicGeometry.Proj (polyGrading K n)).IdealSheafData :=
      (Grassmannian.pluckerMap.{u} 4 7).ker.comap π
    let P (q : Fin 3 ↪ Fin 7) : polyGrading K n 1 :=
      ⟨MvPolynomial.X (Grassmannian.pluckerIndexEquiv 4 7 q), MvPolynomial.isHomogeneous_X K _⟩
    ∃ (forms : Fin 3 → Matrix (Fin 7) (Fin 7) K)
      (f : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 13))
      (e : AlgebraicGeometry.Proj (polyGrading K 13) ⟶ AlgebraicGeometry.Proj (polyGrading K n))
      (g : Y ⟶ AlgebraicGeometry.Proj (polyGrading K n))
      (L : Fin 196 → polyGrading K n 1),
      let C (r : Fin 3) (c : Fin 7) : polyGrading K n 1 :=
        ∑ q : Fin 3 ↪ Fin 7, if q 0 < q 1 ∧ q 2 = c then forms r (q 0) (q 1) • P q else 0
      let I : (AlgebraicGeometry.Proj (polyGrading K n)).IdealSheafData :=
        G ⊔ ⨆ r : Fin 3, ⨆ c : Fin 7,
          zeroScheme (AlgebraicGeometry.Proj (polyGrading K n)) (twistingSheaf (polyGrading K n) 1)
            (degreeSection (polyGrading K n) 1 (C r c))
      let R : Submodule K (polyGrading K n 1) :=
        Submodule.span K
          (Set.range (fun q : Fin 3 ↪ Fin 7 => P q + P ((Equiv.swap (0 : Fin 3) 1).toEmbedding.trans q)) ∪
           Set.range (fun q : Fin 3 ↪ Fin 7 => P q + P ((Equiv.swap (1 : Fin 3) 2).toEmbedding.trans q)) ∪
           Set.range (fun b : Fin 3 × Fin 7 => C b.1 b.2))
      LinearIndependent K forms ∧
      ((∀ r x, forms r x x = 0) ∧ (∀ r x y, forms r x y = -forms r y x) ∧
       ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra K E] (t : Fin 3 → E),
         t ≠ 0 → Matrix.rank (∑ r : Fin 3, t r • (forms r).map (algebraMap K E)) = 6) ∧
      IsClosedImmersion f ∧
      (f ≫ projToSpecCoeff K 13 = p ∧
       Nonempty ((Scheme.Modules.pullback f).obj (twistingSheaf (polyGrading K 13) 1) ≅ M) ∧
       Function.Bijective (pullbackSectionTop f (twistingSheaf (polyGrading K 13) 1))) ∧
      LinearIndependent K L ∧ Submodule.span K (Set.range L) = R ∧
      (IsClosedImmersion e ∧ e ≫ projToSpecCoeff K n = projToSpecCoeff K 13 ∧
       e.ker = (⨆ i : Fin 196, zeroScheme (AlgebraicGeometry.Proj (polyGrading K n))
         (twistingSheaf (polyGrading K n) 1) (degreeSection (polyGrading K n) 1 (L i))) ∧
       Nonempty ((Scheme.Modules.pullback e).obj (twistingSheaf (polyGrading K n) 1) ≅
         twistingSheaf (polyGrading K 13) 1)) ∧ f ≫ e = g ∧
      IsClosedImmersion g ∧ g ≫ projToSpecCoeff K n = p ∧
      g.ker = I ∧ g.ker = G ⊔ e.ker ∧
      (∃ z : Y ≅ I.subscheme, z.hom ≫ I.subschemeι = g ∧
        z.hom ≫ (I.subschemeι ≫ projToSpecCoeff K n) = p ∧
        Nonempty ((Scheme.Modules.pullback z.hom).obj ((Scheme.Modules.pullback
          I.subschemeι).obj (twistingSheaf (polyGrading K n) 1)) ≅
            (Scheme.Modules.pullback g).obj (twistingSheaf (polyGrading K n) 1))) ∧
      Nonempty ((Scheme.Modules.pullback g).obj (twistingSheaf (polyGrading K n) 1) ≅ M) ∧
      Function.Surjective (pullbackSectionTop g (twistingSheaf (polyGrading K n) 1)) ∧
      ∀ F : polyGrading K n 1,
        pullbackSectionTop g (twistingSheaf (polyGrading K n) 1)
          (degreeSection (polyGrading K n) 1 F) = 0 ↔ F ∈ R

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
theorem genusTwelveRecognition_contract_eq :
    GenusTwelveRecognitionStatement.{u} = ExpandedGenusTwelveRecognitionStatement.{u} := rfl

#check GenusTwelveRecognitionStatement.{u}
#check ExpandedGenusTwelveRecognitionStatement.{u}
#print axioms genusTwelveRecognition_contract_eq

end FanoThreefolds.PanelE.GenusTwelveRecognition
