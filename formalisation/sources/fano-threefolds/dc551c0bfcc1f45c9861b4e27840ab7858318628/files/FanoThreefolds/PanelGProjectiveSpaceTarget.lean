import FanoThreefolds.CubicInvariantsProposal

/- Frozen mathematical contract for the sequential Panel G API campaign. -/
open CategoryTheory AlgebraicGeometry MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.SheafOfModules (schemeTensorPower)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

namespace FanoThreefolds.PanelG

@[instance_reducible] noncomputable local instance projectiveSpaceTargetMonoidal
    (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- An actual isomorphism to polynomial Proj over k, with the supplied polarization. -/
def HasPolarizedProjectiveThreeSpace {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (H : X.Modules) : Prop :=
  ∃ e : X ≅ AlgebraicGeometry.Proj (polyGrading k 3),
    e.hom ≫ projToSpecCoeff k 3 = s ∧
    Nonempty ((Scheme.Modules.pullback e.hom).obj (twistingSheaf (polyGrading k 3) 1) ≅ H)

def PrimitiveIndexFourRecognitionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (_hd : topologicalKrullDim X = 3) (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H]
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
    [Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s))],
    Scheme.Modules.IsAmple X (sheafDual (canonicalBundle s)) →
    MMP.Mori.picardNumber s = 1 →
    Scheme.Modules.IsAmple X H →
    Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H hH)) →
    Nonempty (sheafDual (canonicalBundle s) ≅ schemeTensorPower X H hH 4) →
    HasPolarizedProjectiveThreeSpace s H

/-- The actual polynomial projective space and its actual O(1), canonical sheaf,
intersection numbers, integral Picard group, numerical rho and exact index. -/
def ProjectiveThreeSpaceConclusion (k : Type u) [Field k] : Prop :=
  let P := AlgebraicGeometry.Proj (polyGrading k 3)
  let s := projToSpecCoeff k 3
  let H := twistingSheaf (polyGrading k 3) (1 : ℤ)
  let w := canonicalBundle s
  let A := sheafDual w
  IsProjectiveVariety k s ∧ Smooth s ∧ IsIntegral P ∧
    ∃ (hd : topologicalKrullDim P = 3) (_hp : IsProper s)
      (_hH : Stacks.Ample.IsInvertibleModule P H)
      (_hw : Stacks.Ample.IsInvertibleModule P w)
      (_hA : Stacks.Ample.IsInvertibleModule P A),
      Nonempty (w ≅ twistingSheaf (polyGrading k 3) (-4 : ℤ)) ∧
      Scheme.Modules.IsAmple P H ∧ Scheme.Modules.IsAmple P A ∧
      selfIntersectionNumber k s (𝟙 P) 3 hd.le H = 1 ∧
      selfIntersectionNumber k s (𝟙 P) 3 hd.le A = 64 ∧
      ∃ h : Stacks.SheafOfModules.IsInvertible P.presheaf P.ringCatIsSheaf H,
        Function.Bijective (zmultiplesHom P.picardGroup (P.picardClass H h)) ∧
        MMP.Mori.picardNumber s = 1 ∧
        Nonempty (A ≅ schemeTensorPower P H h 4) ∧
        ∀ r : ℤ, 0 < r → ∀ (L : P.Modules)
          (i : Stacks.SheafOfModules.IsInvertible P.presheaf P.ringCatIsSheaf L),
          Nonempty (A ≅ schemeTensorPower P L i r) → r ≤ 4

def ProjectiveThreeSpaceInvariantsStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ProjectiveThreeSpaceConclusion k

def ProjectiveThreeSpaceExistenceStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    Nonempty (AlgebraicGeometry.Proj (polyGrading k 3)) ∧ ProjectiveThreeSpaceConclusion k

def IndexFourPackage : Prop :=
  PrimitiveIndexFourRecognitionStatement.{u} ∧
    ProjectiveThreeSpaceInvariantsStatement.{u} ∧ ProjectiveThreeSpaceExistenceStatement.{u}

end FanoThreefolds.PanelG

open CategoryTheory AlgebraicGeometry MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.SheafOfModules (schemeTensorPower)
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

namespace FanoThreefolds.PanelG.Audit

@[instance_reducible] noncomputable local instance projectiveSpaceAuditMonoidal
    (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- An actual isomorphism to polynomial Proj over k, with the supplied polarization. -/
def ExpandedHasPolarizedProjectiveThreeSpace {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (H : X.Modules) : Prop :=
  ∃ e : X ≅ AlgebraicGeometry.Proj (polyGrading k 3),
    e.hom ≫ projToSpecCoeff k 3 = s ∧
    Nonempty ((Scheme.Modules.pullback e.hom).obj (twistingSheaf (polyGrading k 3) 1) ≅ H)

def ExpandedPrimitiveIndexFourRecognitionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (_hd : topologicalKrullDim X = 3) (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H]
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
    [Stacks.Ample.IsInvertibleModule X ((Stacks.SheafOfModules.dualSheaf X.presheaf X.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms s 3)))],
    Scheme.Modules.IsAmple X ((Stacks.SheafOfModules.dualSheaf X.presheaf X.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms s 3))) →
    MMP.Mori.picardNumber s = 1 →
    Scheme.Modules.IsAmple X H →
    Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H hH)) →
    Nonempty ((Stacks.SheafOfModules.dualSheaf X.presheaf X.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms s 3)) ≅ schemeTensorPower X H hH 4) →
    ExpandedHasPolarizedProjectiveThreeSpace s H

/-- The actual polynomial projective space and its actual O(1), canonical sheaf,
intersection numbers, integral Picard group, numerical rho and exact index. -/
def ExpandedProjectiveThreeSpaceConclusion (k : Type u) [Field k] : Prop :=
  let P := AlgebraicGeometry.Proj (polyGrading k 3)
  let s := projToSpecCoeff k 3
  let H := twistingSheaf (polyGrading k 3) (1 : ℤ)
  let w := Scheme.Hom.relativeDifferentialForms s 3
  let A := Stacks.SheafOfModules.dualSheaf P.presheaf P.ringCatSheaf.2 w
  IsProjectiveVariety k s ∧ Smooth s ∧ IsIntegral P ∧
    ∃ (hd : topologicalKrullDim P = 3) (_hp : IsProper s)
      (_hH : Stacks.Ample.IsInvertibleModule P H)
      (_hw : Stacks.Ample.IsInvertibleModule P w)
      (_hA : Stacks.Ample.IsInvertibleModule P A),
      Nonempty (w ≅ twistingSheaf (polyGrading k 3) (-4 : ℤ)) ∧
      Scheme.Modules.IsAmple P H ∧ Scheme.Modules.IsAmple P A ∧
      intersectionNumber k s (𝟙 P) 3 hd.le (fun _ => H) = 1 ∧
      intersectionNumber k s (𝟙 P) 3 hd.le (fun _ => A) = 64 ∧
      ∃ h : Stacks.SheafOfModules.IsInvertible P.presheaf P.ringCatIsSheaf H,
        Function.Bijective (zmultiplesHom P.picardGroup (P.picardClass H h)) ∧
        MMP.Mori.picardNumber s = 1 ∧
        Nonempty (A ≅ schemeTensorPower P H h 4) ∧
        ∀ r : ℤ, 0 < r → ∀ (L : P.Modules)
          (i : Stacks.SheafOfModules.IsInvertible P.presheaf P.ringCatIsSheaf L),
          Nonempty (A ≅ schemeTensorPower P L i r) → r ≤ 4

def ExpandedProjectiveThreeSpaceInvariantsStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ExpandedProjectiveThreeSpaceConclusion k

def ExpandedProjectiveThreeSpaceExistenceStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    Nonempty (AlgebraicGeometry.Proj (polyGrading k 3)) ∧ ExpandedProjectiveThreeSpaceConclusion k

def ExpandedIndexFourPackage : Prop :=
  ExpandedPrimitiveIndexFourRecognitionStatement.{u} ∧
    ExpandedProjectiveThreeSpaceInvariantsStatement.{u} ∧ ExpandedProjectiveThreeSpaceExistenceStatement.{u}

/- Definitional equality checks compare the named and independently expanded contracts. -/
example : @FanoThreefolds.PanelG.HasPolarizedProjectiveThreeSpace.{u} = @ExpandedHasPolarizedProjectiveThreeSpace.{u} := rfl
example : FanoThreefolds.PanelG.PrimitiveIndexFourRecognitionStatement.{u} = ExpandedPrimitiveIndexFourRecognitionStatement.{u} := rfl
example : FanoThreefolds.PanelG.ProjectiveThreeSpaceConclusion.{u} = ExpandedProjectiveThreeSpaceConclusion.{u} := rfl
example : FanoThreefolds.PanelG.ProjectiveThreeSpaceInvariantsStatement.{u} = ExpandedProjectiveThreeSpaceInvariantsStatement.{u} := rfl
example : FanoThreefolds.PanelG.ProjectiveThreeSpaceExistenceStatement.{u} = ExpandedProjectiveThreeSpaceExistenceStatement.{u} := rfl
example : FanoThreefolds.PanelG.IndexFourPackage.{u} = ExpandedIndexFourPackage.{u} := rfl

end FanoThreefolds.PanelG.Audit
