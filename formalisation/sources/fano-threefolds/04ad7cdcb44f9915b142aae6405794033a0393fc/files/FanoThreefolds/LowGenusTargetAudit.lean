import FanoThreefolds.LowGenusTargets

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u
namespace FanoThreefolds.PanelE.LowGenus.Audit

attribute [local instance] MvPolynomial.gradedAlgebra PanelG.RegularCut.cutBaseInvertible
attribute [local instance] doubleQuadricTwistInvertible doubleQuadricCyclicInvertible

variable {K : Type u} [Field K] {Z : Scheme.{u}}

/-- The numerical rank uses the quotient of real one-cycles by numerical equivalence.
The index uses all integral classes of invertible sheaves on the supplied scheme. -/
def ExpandedConditions (f : Z ⟶ Spec (.of K)) [IsProjectiveVariety K f] [Smooth f]
    (hd : topologicalKrullDim Z = 3) (d : ℤ) : Prop :=
  let L := Stacks.SheafOfModules.dualSheaf Z.presheaf Z.ringCatSheaf.2
    (Scheme.Hom.relativeDifferentialForms f 3)
  letI line : Stacks.Ample.IsInvertibleModule Z L := PanelG.threefoldAnticanonicalInvertible f hd
  let c := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 line
  Scheme.Modules.IsAmple Z L ∧
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ f ⧸ MMP.Mori.OneCycle.numericallyTrivial f)).toENat = 1 ∧
    IsGreatest {n : ℤ | 0 < n ∧ ∃ M : Z.picardGroup, Z.picardClass L c = n • M} 1 ∧
    intersectionNumber K f (𝟙 Z) 3 hd.le (fun _ : Fin 3 => L) = d

def ExpandedSystem (f : Z ⟶ Spec (.of K)) {N : ℕ}
    (i : Z ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (N+1)) K)) : Prop :=
  i ≫ projToSpecCoeff K N = f ∧
    Nonempty ((Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading K N) 1) ≅
      Stacks.SheafOfModules.dualSheaf Z.presheaf Z.ringCatSheaf.2
        (Scheme.Hom.relativeDifferentialForms f 3)) ∧
    Function.Bijective (pullbackSectionTop i (twistingSheaf (polyGrading K N) 1))

/-- The degree is taken on the true function fields. The branch ideal, algebra,
cover, and projection are attached to the same quartic on the scheme image. -/
def ExpandedDoubleCover (j : Z ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 5) K)) :
    Prop :=
  let B := j.ker.subscheme
  let i := j.ker.subschemeι
  ∃ q : MvPolynomial.homogeneousSubmodule (Fin 5) K 2, (q : MvPolynomial (Fin 5) K) ≠ 0 ∧
    j.ker = PanelG.Audit.ExpandedQuadricThreefoldIdeal K q ∧ Smooth (i ≫ projToSpecCoeff K 4) ∧
    ∃ (_ : IsIntegral Z) (_ : IsIntegral B) (p : Z ⟶ B) (_ : IsFinite p) (_ : IsDominant p),
      p ≫ i = j ∧ Function.Surjective p ∧
      (letI := (dominantFunctionFieldMap p).toAlgebra
       Module.finrank B.functionField Z.functionField) = 2 ∧ Flat p ∧
      ∃ b : Γ((Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading K 4) 4), ⊤),
        b ≠ 0 ∧ Smooth ((zeroScheme B (restrictedTwist i 4) b).subschemeι ≫ i ≫ projToSpecCoeff K 4) ∧
        Nonempty (Stacks.AffineAlgebraEquivalence.pushforwardAlgebra p ≅
          MMP.Mori.cyclicCoverAlgebra (restrictedTwist i (-2)) 2
            ((doubleQuadricSquareDualIso i).hom ≫ dualEvalHom (restrictedTwist i 4) b)) ∧
        ∃ e : Z ≅ MMP.Mori.cyclicCover (restrictedTwist i (-2)) 2
            ((doubleQuadricSquareDualIso i).hom ≫ dualEvalHom (restrictedTwist i 4) b),
          e.hom ≫ MMP.Mori.cyclicCoverToBase (restrictedTwist i (-2)) 2
            ((doubleQuadricSquareDualIso i).hom ≫ dualEvalHom (restrictedTwist i 4) b) = p

def ExpandedThree : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Z : Scheme.{u})
    (f : Z ⟶ Spec (.of K)) [IsProjectiveVariety K f] [Smooth f] (hd : topologicalKrullDim Z = 3),
    ExpandedConditions f hd 4 →
    ∃ j : Z ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 5) K),
      IsFinite j ∧ ExpandedSystem f j ∧
      ((IsClosedImmersion j ∧ ∃ F : MvPolynomial.homogeneousSubmodule (Fin 5) K 4,
        (F : MvPolynomial (Fin 5) K) ≠ 0 ∧
        j.ker = zeroScheme (AlgebraicGeometry.Proj (polyGrading K 4)) (twistingSheaf (polyGrading K 4) 4) (degreeSection (polyGrading K 4) 4 F)) ∨
        ExpandedDoubleCover j)

def ExpandedFour : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Z : Scheme.{u})
    (f : Z ⟶ Spec (.of K)) [IsProjectiveVariety K f] [Smooth f] (hd : topologicalKrullDim Z = 3),
    ExpandedConditions f hd 6 →
    ∃ j : Z ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 6) K),
      IsClosedImmersion j ∧ ExpandedSystem f j ∧
      ∃ (q : MvPolynomial.homogeneousSubmodule (Fin 6) K 2)
        (c : MvPolynomial.homogeneousSubmodule (Fin 6) K 3),
        RingTheory.Sequence.IsRegular (MvPolynomial (Fin 6) K) [q.val,c.val] ∧
        j.ker = zeroScheme (AlgebraicGeometry.Proj (polyGrading K 5)) (twistingSheaf (polyGrading K 5) 2) (degreeSection (polyGrading K 5) 2 q) ⊔
          zeroScheme (AlgebraicGeometry.Proj (polyGrading K 5)) (twistingSheaf (polyGrading K 5) 3) (degreeSection (polyGrading K 5) 3 c)

def ExpandedFive : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Z : Scheme.{u})
    (f : Z ⟶ Spec (.of K)) [IsProjectiveVariety K f] [Smooth f] (hd : topologicalKrullDim Z = 3),
    ExpandedConditions f hd 8 →
    ∃ j : Z ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 7) K),
      IsClosedImmersion j ∧ ExpandedSystem f j ∧
      ∃ q r t : MvPolynomial.homogeneousSubmodule (Fin 7) K 2,
        RingTheory.Sequence.IsRegular (MvPolynomial (Fin 7) K) [q.val,r.val,t.val] ∧
        j.ker = zeroScheme (AlgebraicGeometry.Proj (polyGrading K 6)) (twistingSheaf (polyGrading K 6) 2) (degreeSection (polyGrading K 6) 2 q) ⊔
          zeroScheme (AlgebraicGeometry.Proj (polyGrading K 6)) (twistingSheaf (polyGrading K 6) 2) (degreeSection (polyGrading K 6) 2 r) ⊔
          zeroScheme (AlgebraicGeometry.Proj (polyGrading K 6)) (twistingSheaf (polyGrading K 6) 2) (degreeSection (polyGrading K 6) 2 t)

theorem three_exact : GenusThreeRecognitionStatement.{u} = ExpandedThree.{u} := rfl
theorem four_exact : GenusFourRecognitionStatement.{u} = ExpandedFour.{u} := rfl
theorem five_exact : GenusFiveRecognitionStatement.{u} = ExpandedFive.{u} := rfl

#print axioms FanoThreefolds.PanelE.LowGenus.GenusThreeRecognitionStatement
#print axioms FanoThreefolds.PanelE.LowGenus.GenusFourRecognitionStatement
#print axioms FanoThreefolds.PanelE.LowGenus.GenusFiveRecognitionStatement
#print axioms FanoThreefolds.PanelE.LowGenus.Audit.three_exact
#print axioms FanoThreefolds.PanelE.LowGenus.Audit.four_exact
#print axioms FanoThreefolds.PanelE.LowGenus.Audit.five_exact

end FanoThreefolds.PanelE.LowGenus.Audit
