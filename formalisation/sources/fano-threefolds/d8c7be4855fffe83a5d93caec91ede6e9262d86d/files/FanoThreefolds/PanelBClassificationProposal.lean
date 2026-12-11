import FanoThreefolds.PanelBRemainingProposals
import FanoThreefolds.DoubleSolidProposal
import FanoThreefolds.QuadricsProposal
import FanoThreefolds.RecognitionProposal
import FanoThreefolds.PanelBProposal

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u

namespace FanoThreefolds.PanelB.DegreeBound

@[instance_reducible] noncomputable local instance modelMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- Original-field presentation including the smooth quartic branch, the actual
finite flat map, and the isomorphism over polynomial projective three-space. -/
def HasPolarizedDoubleSolid {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (H : X.Modules) : Prop :=
  ∃ π : X ⟶ DoubleSolidBase k, HasCompleteDoubleSolidMap s H π ∧
    ∃ F : polyGrading k 3 4, F.val ≠ 0 ∧ IsSmoothQuarticBranch F ∧ QuarticBranchIdealAgreement F ∧
      HasQuarticPushforwardAlgebra π F ∧ ∃ e : X ≅ QuarticDoubleCover F, e.hom ≫ quarticDoubleProjection F = π

/-- Five-model exhaustion by actual polarized presentations, over the original
field and with the original degree. Existence and moduli of model families are
separate theorems. -/
def RankOneIndexTwoModelStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) [Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s))]
    (a : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf (sheafDual (canonicalBundle s))),
    Scheme.Modules.IsAmple X (sheafDual (canonicalBundle s)) → MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ l : X.picardGroup, X.picardClass (sheafDual (canonicalBundle s)) a = r • l} 2 →
    ∃ (H : X.Modules) (h : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
      (i : Stacks.Ample.IsInvertibleModule X H), letI := i
      let d := selfIntersectionNumber k s (𝟙 X) 3 hd.le H
      Scheme.Modules.IsAmple X H ∧ Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H h)) ∧
        Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H) ∧
        ((d = 1 ∧ DegreeOne.HasPolarizedWeightedSextic s H) ∨
         (d = 2 ∧ HasPolarizedDoubleSolid s H) ∨
         (d = 3 ∧ HasPolarizedCubicPresentation s H) ∨
         (d = 4 ∧ HasPolarizedTwoQuadrics s H) ∨
         (d = 5 ∧ HasDegreeFivePresentation s H))

end FanoThreefolds.PanelB.DegreeBound

namespace FanoThreefolds.PanelBAudit
open FanoThreefolds.PanelB
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- The actual original-field models in their five degrees. The exact root
condition is in the integral Picard group; the input numerical rank uses
real one-cycles modulo numerical equivalence. -/
def ExpandedRankOneIndexTwoModels : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (f : Y ⟶ Spec (.of K)) [IsProjectiveVariety K f] [Smooth f]
    (dim : topologicalKrullDim Y = 3)
    [Stacks.Ample.IsInvertibleModule Y (sheafDual (Scheme.Hom.relativeDifferentialForms f 3))]
    (lineA : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
      (sheafDual (Scheme.Hom.relativeDifferentialForms f 3))),
    let A := sheafDual (Scheme.Hom.relativeDifferentialForms f 3)
    Scheme.Modules.IsAmple Y A →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ f ⧸ MMP.Mori.OneCycle.numericallyTrivial f)).toENat = 1 →
    IsGreatest {m : ℤ | 0 < m ∧ ∃ c : Y.picardGroup, Y.picardClass A lineA = m • c} 2 →
    ∃ (L : Y.Modules) (line : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L)
      (inv : Stacks.Ample.IsInvertibleModule Y L), letI := inv
      let n := intersectionNumber K f (𝟙 Y) 3 dim.le (fun _ => L)
      Scheme.Modules.IsAmple Y L ∧ Function.Bijective (zmultiplesHom Y.picardGroup (Y.picardClass L line)) ∧
        Nonempty (A ≅ Stacks.SheafOfModules.schemeTensor Y L L) ∧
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
             j.ker = (⨆ i : Fin 5, formIdeal K 2 (pluckerQuadrics K i)) ⊔ ⨆ i : Fin 3, formIdeal K 1 (a i)))

set_option maxRecDepth 6000 in
example : DegreeBound.RankOneIndexTwoModelStatement.{u} = ExpandedRankOneIndexTwoModels.{u} := rfl

end FanoThreefolds.PanelBAudit
