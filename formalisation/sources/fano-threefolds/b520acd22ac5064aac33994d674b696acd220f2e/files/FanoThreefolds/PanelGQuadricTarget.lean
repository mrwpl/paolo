import FanoThreefolds.CubicInvariantsProposal

/- Frozen mathematical contract for the sequential Panel G API campaign. -/
open CategoryTheory AlgebraicGeometry MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.SheafOfModules (schemeTensorPower)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

namespace FanoThreefolds.PanelG

@[instance_reducible] noncomputable local instance quadricTargetMonoidal
    (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- The scheme-theoretic zero scheme of a degree-two section on actual P4.
This is intentionally different from FanoThreefolds.quadricIdeal, which lives in P5. -/
noncomputable def quadricThreefoldIdeal (k : Type u) [Field k] (F : polyGrading k 4 2) :
    (AlgebraicGeometry.Proj (polyGrading k 4)).IdealSheafData :=
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 4) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 4) (2 : ℤ)
  zeroScheme _ (twistingSheaf (polyGrading k 4) (2 : ℤ)) (degreeSection (polyGrading k 4) 2 F)

noncomputable abbrev quadricThreefoldTwist {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) (a : ℤ) : X.Modules :=
  (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k 4) a)

/-- The entire closed immersion, not just its set-theoretic support, is the zero
scheme of an actual nonzero quadratic form. The isomorphism identifies H with O(1). -/
def HasPolarizedQuadricThreefold {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (H : X.Modules) : Prop :=
  ∃ j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4), IsClosedImmersion j ∧
    j ≫ projToSpecCoeff k 4 = s ∧ Nonempty (quadricThreefoldTwist j 1 ≅ H) ∧
    ∃ F : polyGrading k 4 2, (F : MvPolynomial (Fin 5) k) ≠ 0 ∧
      j.ker = quadricThreefoldIdeal k F

def PrimitiveIndexThreeRecognitionStatement : Prop :=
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
    Nonempty (sheafDual (canonicalBundle s) ≅ schemeTensorPower X H hH 3) →
    HasPolarizedQuadricThreefold s H

def QuadricThreefoldConclusion {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) : Prop :=
  let s := j ≫ projToSpecCoeff k 4
  let H := quadricThreefoldTwist j 1
  let w := canonicalBundle s
  let A := sheafDual w
  IsProjectiveVariety k s ∧ Smooth s ∧ IsIntegral X ∧
    ∃ (hd : topologicalKrullDim X = 3) (_hp : IsProper s)
      (_hH : Stacks.Ample.IsInvertibleModule X H)
      (_hw : Stacks.Ample.IsInvertibleModule X w)
      (_hA : Stacks.Ample.IsInvertibleModule X A),
      Nonempty (w ≅ quadricThreefoldTwist j (-3)) ∧
      Scheme.Modules.IsAmple X H ∧ Scheme.Modules.IsAmple X A ∧
      selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 2 ∧
      selfIntersectionNumber k s (𝟙 X) 3 hd.le A = 54 ∧
      ∃ h : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H,
        Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H h)) ∧
        MMP.Mori.picardNumber s = 1 ∧
        Nonempty (A ≅ schemeTensorPower X H h 3) ∧
        ∀ r : ℤ, 0 < r → ∀ (L : X.Modules)
          (i : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L),
          Nonempty (A ≅ schemeTensorPower X L i r) → r ≤ 3

def SmoothQuadricThreefoldStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) [IsClosedImmersion j]
    (F : polyGrading k 4 2), (F : MvPolynomial (Fin 5) k) ≠ 0 →
    j.ker = quadricThreefoldIdeal k F → Smooth (j ≫ projToSpecCoeff k 4) →
    QuadricThreefoldConclusion j

/-- An explicit diagonal quadratic equation, with a nonempty smooth zero scheme.
All remaining invariants of this model are supplied by the preceding statement. -/
def SmoothQuadricThreefoldExistenceStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ F : polyGrading k 4 2,
      (F : MvPolynomial (Fin 5) k) = ∑ i : Fin 5, MvPolynomial.X i ^ 2 ∧
      (F : MvPolynomial (Fin 5) k) ≠ 0 ∧
      let D := quadricThreefoldIdeal k F
      Nonempty D.subscheme ∧ Smooth (D.subschemeι ≫ projToSpecCoeff k 4)

def IndexThreePackage : Prop :=
  PrimitiveIndexThreeRecognitionStatement.{u} ∧
    SmoothQuadricThreefoldStatement.{u} ∧ SmoothQuadricThreefoldExistenceStatement.{u}

end FanoThreefolds.PanelG

open CategoryTheory AlgebraicGeometry MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.SheafOfModules (schemeTensorPower)
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

namespace FanoThreefolds.PanelG.Audit

@[instance_reducible] noncomputable local instance quadricAuditMonoidal
    (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- The scheme-theoretic zero scheme of a degree-two section on actual P4.
This is intentionally different from FanoThreefolds.quadricIdeal, which lives in P5. -/
noncomputable def ExpandedQuadricThreefoldIdeal (k : Type u) [Field k] (F : polyGrading k 4 2) :
    (AlgebraicGeometry.Proj (polyGrading k 4)).IdealSheafData :=
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 4) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 4) (2 : ℤ)
  zeroScheme _ (twistingSheaf (polyGrading k 4) (2 : ℤ)) (degreeSection (polyGrading k 4) 2 F)

noncomputable abbrev ExpandedQuadricThreefoldTwist {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) (a : ℤ) : X.Modules :=
  (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k 4) a)

/-- The entire closed immersion, not just its set-theoretic support, is the zero
scheme of an actual nonzero quadratic form. The isomorphism identifies H with O(1). -/
def ExpandedHasPolarizedQuadricThreefold {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (H : X.Modules) : Prop :=
  ∃ j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4), IsClosedImmersion j ∧
    j ≫ projToSpecCoeff k 4 = s ∧ Nonempty (ExpandedQuadricThreefoldTwist j 1 ≅ H) ∧
    ∃ F : polyGrading k 4 2, (F : MvPolynomial (Fin 5) k) ≠ 0 ∧
      j.ker = ExpandedQuadricThreefoldIdeal k F

def ExpandedPrimitiveIndexThreeRecognitionStatement : Prop :=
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
      (Scheme.Hom.relativeDifferentialForms s 3)) ≅ schemeTensorPower X H hH 3) →
    ExpandedHasPolarizedQuadricThreefold s H

def ExpandedQuadricThreefoldConclusion {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) : Prop :=
  let s := j ≫ projToSpecCoeff k 4
  let H := ExpandedQuadricThreefoldTwist j 1
  let w := Scheme.Hom.relativeDifferentialForms s 3
  let A := Stacks.SheafOfModules.dualSheaf X.presheaf X.ringCatSheaf.2 w
  IsProjectiveVariety k s ∧ Smooth s ∧ IsIntegral X ∧
    ∃ (hd : topologicalKrullDim X = 3) (_hp : IsProper s)
      (_hH : Stacks.Ample.IsInvertibleModule X H)
      (_hw : Stacks.Ample.IsInvertibleModule X w)
      (_hA : Stacks.Ample.IsInvertibleModule X A),
      Nonempty (w ≅ ExpandedQuadricThreefoldTwist j (-3)) ∧
      Scheme.Modules.IsAmple X H ∧ Scheme.Modules.IsAmple X A ∧
      intersectionNumber k s (𝟙 X) 3 hd.le (fun _ => H) = 2 ∧
      intersectionNumber k s (𝟙 X) 3 hd.le (fun _ => A) = 54 ∧
      ∃ h : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H,
        Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H h)) ∧
        MMP.Mori.picardNumber s = 1 ∧
        Nonempty (A ≅ schemeTensorPower X H h 3) ∧
        ∀ r : ℤ, 0 < r → ∀ (L : X.Modules)
          (i : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L),
          Nonempty (A ≅ schemeTensorPower X L i r) → r ≤ 3

def ExpandedSmoothQuadricThreefoldStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) [IsClosedImmersion j]
    (F : polyGrading k 4 2), (F : MvPolynomial (Fin 5) k) ≠ 0 →
    j.ker = ExpandedQuadricThreefoldIdeal k F → Smooth (j ≫ projToSpecCoeff k 4) →
    ExpandedQuadricThreefoldConclusion j

/-- An explicit diagonal quadratic equation, with a nonempty smooth zero scheme.
All remaining invariants of this model are supplied by the preceding statement. -/
def ExpandedSmoothQuadricThreefoldExistenceStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ F : polyGrading k 4 2,
      (F : MvPolynomial (Fin 5) k) = ∑ i : Fin 5, MvPolynomial.X i ^ 2 ∧
      (F : MvPolynomial (Fin 5) k) ≠ 0 ∧
      let D := ExpandedQuadricThreefoldIdeal k F
      Nonempty D.subscheme ∧ Smooth (D.subschemeι ≫ projToSpecCoeff k 4)

def ExpandedIndexThreePackage : Prop :=
  ExpandedPrimitiveIndexThreeRecognitionStatement.{u} ∧
    ExpandedSmoothQuadricThreefoldStatement.{u} ∧ ExpandedSmoothQuadricThreefoldExistenceStatement.{u}

/- Definitional equality checks compare the named and independently expanded contracts. -/
example : @FanoThreefolds.PanelG.HasPolarizedQuadricThreefold.{u} = @ExpandedHasPolarizedQuadricThreefold.{u} := rfl
example : FanoThreefolds.PanelG.PrimitiveIndexThreeRecognitionStatement.{u} = ExpandedPrimitiveIndexThreeRecognitionStatement.{u} := rfl
example : @FanoThreefolds.PanelG.QuadricThreefoldConclusion.{u} = @ExpandedQuadricThreefoldConclusion.{u} := rfl
example : FanoThreefolds.PanelG.SmoothQuadricThreefoldStatement.{u} = ExpandedSmoothQuadricThreefoldStatement.{u} := rfl
example : FanoThreefolds.PanelG.SmoothQuadricThreefoldExistenceStatement.{u} = ExpandedSmoothQuadricThreefoldExistenceStatement.{u} := rfl
example : FanoThreefolds.PanelG.IndexThreePackage.{u} = ExpandedIndexThreePackage.{u} := rfl

end FanoThreefolds.PanelG.Audit
