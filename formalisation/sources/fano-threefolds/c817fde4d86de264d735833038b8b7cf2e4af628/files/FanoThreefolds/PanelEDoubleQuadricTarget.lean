import FanoThreefolds.PanelETarget
import FanoThreefolds.PanelGQuadricTarget
import FanoThreefolds.CubicAdjunction
import FanoThreefolds.DoubleSolidProposal

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE

@[instance_reducible] noncomputable local instance doubleQuadricTensor (S : Scheme.{u}) :
    MonoidalCategory S.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal S.sheaf.obj S.ringCatSheaf.property

variable {k : Type u} [Field k] {Q X : Scheme.{u}}
  (j : Q ⟶ AlgebraicGeometry.Proj (polyGrading k 4))

theorem doubleQuadricTwistInvertible (n : ℤ) : Stacks.Ample.IsInvertibleModule Q (restrictedTwist j n) := by
  let L : (AlgebraicGeometry.Proj (polyGrading k 4)).Modules := twistingSheaf (polyGrading k 4) n
  letI : Stacks.Ample.IsInvertibleModule _ L :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf (polyGrading k 4)
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 4) n
  exact isInvertible_pullbackObj j L

theorem doubleQuadricCyclicInvertible (n : ℤ) :
    AlgebraicGeometry.SheafOfModules.IsInvertible Q.sheaf.obj Q.ringCatSheaf.property (restrictedTwist j n) :=
  (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 (doubleQuadricTwistInvertible j n)

attribute [local instance] doubleQuadricTwistInvertible doubleQuadricCyclicInvertible

noncomputable def doubleQuadricBranchIdeal (b : Γ(restrictedTwist j 4, ⊤)) : Q.IdealSheafData :=
  zeroScheme Q (restrictedTwist j 4) b

/-- The square of the odd summand O_Q(-2) is the dual of the quartic line. -/
noncomputable def doubleQuadricSquareDualIso :
    (MMP.Mori.cyclicCoverSituation (restrictedTwist j (-2))).symmetricAlgebra.piece (2 : ℤ) ≅
      Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf (restrictedTwist j 4) := by
  let T := restrictedTwist j
  let e : T 4 ⊗ T (-4) ≅ 𝟙_ Q.Modules :=
    restrictedTwistProduct j 4 (-4) 0 (by decide) ≪≫ restrictedTwistZero j
  exact (MMP.Mori.cyclicCoverSituation (T (-2))).symmetricPieceIsoTensorPower 2 ≪≫
    restrictedTwistProduct j (-2) (-2) (-4) (by decide) ≪≫
    Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf Q.presheaf Q.ringCatSheaf.2
      (T 4) (T (-4)) e

noncomputable def doubleQuadricPairing (b : Γ(restrictedTwist j 4, ⊤)) :
    (MMP.Mori.cyclicCoverSituation (restrictedTwist j (-2))).symmetricAlgebra.piece (2 : ℤ) ⟶
      _root_.SheafOfModules.unit Q.ringCatSheaf :=
  (doubleQuadricSquareDualIso j).hom ≫ dualEvalHom (restrictedTwist j 4) b

noncomputable abbrev DoubleQuadricCover (b : Γ(restrictedTwist j 4, ⊤)) : Scheme.{u} :=
  MMP.Mori.cyclicCover (restrictedTwist j (-2)) 2 (doubleQuadricPairing j b)

noncomputable abbrev doubleQuadricProjection (b : Γ(restrictedTwist j 4, ⊤)) :
    DoubleQuadricCover j b ⟶ Q :=
  MMP.Mori.cyclicCoverToBase (restrictedTwist j (-2)) 2 (doubleQuadricPairing j b)

/-- An isomorphism of the actual sheaves of algebras, over the base structure sheaf,
with the cyclic algebra determined by the supplied quartic section. -/
def HasDoubleQuadricAlgebra (π : X ⟶ Q) (b : Γ(restrictedTwist j 4, ⊤)) : Prop :=
  Nonempty (Stacks.AffineAlgebraEquivalence.pushforwardAlgebra π ≅
    MMP.Mori.cyclicCoverAlgebra (restrictedTwist j (-2)) 2 (doubleQuadricPairing j b))

def DoubleQuadricConclusion (π : X ⟶ Q) : Prop :=
  let s := π ≫ j ≫ projToSpecCoeff k 4
  let T := fun n : ℤ => (Scheme.Modules.pullback π).obj (restrictedTwist j n)
  let H := T 1
  let w := canonicalBundle s
  let A := sheafDual w
  IsProjectiveVariety k s ∧ Smooth s ∧ IsIntegral X ∧
    ∃ (dim : topologicalKrullDim X = 3) (_hp : IsProper s)
      (_hH : Stacks.Ample.IsInvertibleModule X H)
      (_hw : Stacks.Ample.IsInvertibleModule X w) (hA : Stacks.Ample.IsInvertibleModule X A),
      Nonempty (w ≅ T (-1)) ∧ Nonempty (A ≅ H) ∧
      Scheme.Modules.IsAmple X H ∧ Scheme.Modules.IsAmple X A ∧
      selfIntersectionNumber k s (𝟙 X) 3 dim.le H = 4 ∧
      selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 4 ∧
      ∃ h : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H,
        Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H h)) ∧ MMP.Mori.picardNumber s = 1 ∧
        IsGreatest {r : ℤ | 0 < r ∧ ∃ c : X.picardGroup, X.picardClass A
          ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 hA) = r • c} 1

def SmoothDoubleQuadricStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 4)) [IsClosedImmersion i] (F : polyGrading K 4 2),
    F.val ≠ 0 → i.ker = PanelG.quadricThreefoldIdeal K F → Smooth (i ≫ projToSpecCoeff K 4) →
    ∀ (b : Γ(restrictedTwist i 4, ⊤)), b ≠ 0 →
      Smooth ((doubleQuadricBranchIdeal i b).subschemeι ≫ i ≫ projToSpecCoeff K 4) →
      ∀ (Z : Scheme.{u}) (p : Z ⟶ Y) [IsFinite p] [Flat p],
        HasDoubleQuadricAlgebra i p b → DoubleQuadricConclusion i p

def GenusThreeConstructionStatement : Prop := SmoothQuarticThreefoldStatement.{u} ∧ SmoothDoubleQuadricStatement.{u}

namespace Audit

def ExpandedDoubleQuadricConclusion {K : Type u} [Field K] {B Z : Scheme.{u}}
    (i : B ⟶ AlgebraicGeometry.Proj (polyGrading K 4)) (f : Z ⟶ B) : Prop :=
  let g := f ≫ i ≫ projToSpecCoeff K 4
  let L := (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading K 4) 1))
  let C := Scheme.Hom.relativeDifferentialForms g 3
  let N := Stacks.SheafOfModules.dualSheaf Z.presheaf Z.ringCatSheaf.2 C
  IsProjectiveVariety K g ∧ Smooth g ∧ IsIntegral Z ∧
    ∃ (d : topologicalKrullDim Z = 3) (_ : IsProper g) (_ : Stacks.Ample.IsInvertibleModule Z L)
      (_ : Stacks.Ample.IsInvertibleModule Z C) (inv : Stacks.Ample.IsInvertibleModule Z N),
      Nonempty (C ≅ (Scheme.Modules.pullback f).obj
        ((Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading K 4) (-1)))) ∧
      Nonempty (N ≅ L) ∧ Scheme.Modules.IsAmple Z L ∧ Scheme.Modules.IsAmple Z N ∧
      intersectionNumber K g (𝟙 Z) 3 d.le (fun _ : Fin 3 => L) = 4 ∧
      intersectionNumber K g (𝟙 Z) 3 d.le (fun _ : Fin 3 => N) = 4 ∧
      ∃ line : Stacks.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 L,
        Function.Bijective (fun n : ℤ => n • Z.picardClass L line) ∧
        (Module.rank ℝ (MMP.Mori.OneCycle ℝ g ⧸ MMP.Mori.OneCycle.numericallyTrivial g)).toENat = 1 ∧
        IsGreatest {n : ℤ | 0 < n ∧ ∃ M : Z.picardGroup,
          Z.picardClass N ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ N).2 inv) = n • M} 1

def ExpandedSmoothDoubleQuadric : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (B : Scheme.{u})
    (i : B ⟶ AlgebraicGeometry.Proj (polyGrading K 4)) [IsClosedImmersion i] (E : polyGrading K 4 2),
    (E : MvPolynomial (Fin 5) K) ≠ 0 → i.ker = PanelG.Audit.ExpandedQuadricThreefoldIdeal K E →
    Smooth (i ≫ projToSpecCoeff K 4) →
    ∀ (a : Γ((Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading K 4) 4), ⊤)), a ≠ 0 →
      Smooth ((zeroScheme B (restrictedTwist i 4) a).subschemeι ≫ i ≫ projToSpecCoeff K 4) →
      ∀ (Z : Scheme.{u}) (f : Z ⟶ B) [IsFinite f] [Flat f],
        Nonempty (Stacks.AffineAlgebraEquivalence.pushforwardAlgebra f ≅
          Stacks.AffineAlgebraEquivalence.pushforwardAlgebra
            (MMP.Mori.cyclicCoverToBase (restrictedTwist i (-2)) 2
              ((doubleQuadricSquareDualIso i).hom ≫ dualEvalHom (restrictedTwist i 4) a))) →
        ExpandedDoubleQuadricConclusion i f

example : SmoothDoubleQuadricStatement.{u} = ExpandedSmoothDoubleQuadric.{u} := rfl
example : GenusThreeConstructionStatement.{u} =
    (ExpandedSmoothQuartic.{u} ∧ ExpandedSmoothDoubleQuadric.{u}) := rfl

/-- The original unrestricted map targets are locked by their independent stalk and image expansions. -/
example : (AnticanonicalGlobalGenerationStatement.{u} ∧ AnticanonicalMapStatement.{u}) =
    (ExpandedGeneration.{u} ∧ ExpandedMap.{u}) := rfl

end Audit
end FanoThreefolds.PanelE
