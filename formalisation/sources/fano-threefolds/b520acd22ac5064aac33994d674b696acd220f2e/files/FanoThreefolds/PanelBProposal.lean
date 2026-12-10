import FanoThreefolds.QuadricsProposal
import StacksFrontier.AlgebraicGeometry.GrassmannianScheme.Projective
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.Twist
open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

namespace FanoThreefolds.PanelB

@[instance_reducible] noncomputable local instance proposalMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- Six indices encode Xa*Xb-Xc*Xd+Xe*Xf as an actual homogeneous quadric. -/
noncomputable def threeTermQuadric (k : Type u) [Field k]
    (a b c d e f : Fin 10) : polyGrading k 9 2 :=
  ⟨MvPolynomial.X a * MvPolynomial.X b - MvPolynomial.X c * MvPolynomial.X d +
      MvPolynomial.X e * MvPolynomial.X f,
    (((MvPolynomial.isHomogeneous_X k a).mul (MvPolynomial.isHomogeneous_X k b)).sub
      ((MvPolynomial.isHomogeneous_X k c).mul (MvPolynomial.isHomogeneous_X k d))).add
      ((MvPolynomial.isHomogeneous_X k e).mul (MvPolynomial.isHomogeneous_X k f))⟩

/-- Coordinates 01,02,03,04,12,13,14,23,24,34 and the five increasing four-tuples. -/
noncomputable def pluckerQuadrics (k : Type u) [Field k] : Fin 5 → polyGrading k 9 2 :=
  ![threeTermQuadric k 0 7 1 5 2 4,
    threeTermQuadric k 0 8 1 6 3 4,
    threeTermQuadric k 0 9 2 6 3 5,
    threeTermQuadric k 1 9 2 8 3 7,
    threeTermQuadric k 4 9 5 8 6 7]

noncomputable def formIdeal (k : Type u) [Field k] (d : ℕ) (F : polyGrading k 9 d) :
    (AlgebraicGeometry.Proj (polyGrading k 9)).IdealSheafData :=
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 9) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 9) (d : ℤ)
  zeroScheme _ (twistingSheaf (polyGrading k 9) (d : ℤ))
    (degreeSection (polyGrading k 9) d F)

/-- The five homogeneous Plücker equations with the increasing-pair ordering. -/
noncomputable def pluckerIdeal (k : Type u) [Field k] :
    (AlgebraicGeometry.Proj (polyGrading k 9)).IdealSheafData :=
  ⨆ i : Fin 5, formIdeal k 2 (pluckerQuadrics k i)

/-- Literal scheme-theoretic linear section in P9. -/
noncomputable def linearSectionIdeal (k : Type u) [Field k]
    (L : Fin 3 → polyGrading k 9 1) :
    (AlgebraicGeometry.Proj (polyGrading k 9)).IdealSheafData :=
  pluckerIdeal k ⊔ ⨆ i : Fin 3, formIdeal k 1 (L i)

noncomputable abbrev sectionTwist {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) (n : ℤ) : X.Modules :=
  (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k 9) n)

def HasDegreeFivePresentation {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (H : X.Modules) : Prop :=
  ∃ j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9), IsClosedImmersion j ∧
    j ≫ projToSpecCoeff k 9 = s ∧ Nonempty (sectionTwist j 1 ≅ H) ∧
    ∃ L : Fin 3 → polyGrading k 9 1,
      LinearIndependent k L ∧ j.ker = linearSectionIdeal k L

/-- Full supplied-model invariants, none of which is assumed in the literal equations. -/
def DegreeFiveConclusion {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) : Prop :=
  let s := j ≫ projToSpecCoeff k 9
  let H := sectionTwist j 1
  let w := canonicalBundle s
  let A := sheafDual w
  IsProjectiveVariety k s ∧ Smooth s ∧ IsIntegral X ∧
    ∃ (hd : topologicalKrullDim X = 3) (_hp : IsProper s)
      (hH : Stacks.Ample.IsInvertibleModule X H) (_hw : Stacks.Ample.IsInvertibleModule X w)
      (_hA : Stacks.Ample.IsInvertibleModule X A),
      Nonempty (w ≅ sectionTwist j (-2)) ∧ Nonempty (A ≅ H ⊗ H) ∧
      Scheme.Modules.IsAmple X H ∧ Scheme.Modules.IsAmple X A ∧
      selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 5 ∧
      selfIntersectionNumber k s (𝟙 X) 3 hd.le A = 40 ∧
      ∃ h : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H,
        Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H h)) ∧
        MMP.Mori.picardNumber s = 1 ∧
        Nonempty (A ≅ Stacks.SheafOfModules.schemeTensorPower X H h 2) ∧
        ∀ r : ℤ, 0 < r → ∀ (L : X.Modules)
          (i : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L),
          Nonempty (A ≅ Stacks.SheafOfModules.schemeTensorPower X L i r) → r ≤ 2

def SmoothDegreeFiveSectionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) [IsClosedImmersion j]
    (L : Fin 3 → polyGrading k 9 1), LinearIndependent k L →
    j.ker = linearSectionIdeal k L → Smooth (j ≫ projToSpecCoeff k 9) →
    topologicalKrullDim X = 3 → DegreeFiveConclusion j

def DegreeFiveCompleteEmbeddingStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H),
    Scheme.Modules.IsAmple X H → Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H) →
    selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 5 →
    Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H hH)) →
    ∃ i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6), IsClosedImmersion i ∧
      i ≫ projToSpecCoeff k 6 = s ∧
      Nonempty ((Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading k 6) 1) ≅ H) ∧
      Function.Bijective (pullbackSectionTop i (twistingSheaf (polyGrading k 6) 1))

def PrimitiveDegreeFiveRecognitionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H),
    Scheme.Modules.IsAmple X H → Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H) →
    selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 5 →
    Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H hH)) →
    Module.finrank k (globalSectionsOverField k s H) = 7 ∧
      PolarizationVeryAmple s H ∧ HasDegreeFivePresentation s H

def DegreeFiveExampleStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ L : Fin 3 → polyGrading k 9 1, LinearIndependent k L ∧
      let D := linearSectionIdeal k L
      Nonempty D.subscheme ∧ Smooth (D.subschemeι ≫ projToSpecCoeff k 9) ∧
      topologicalKrullDim D.subscheme = 3 ∧ DegreeFiveConclusion D.subschemeι

noncomputable abbrev coefficientSpace (k : Type u) [Field k] : Scheme.{u} :=
  Spec (.of (MvPolynomial (Fin 3 × Fin 10) k))

noncomputable def coefficientPoint (k : Type u) [Field k] (c : Fin 3 × Fin 10 → k) :
    Spec (.of k) ⟶ coefficientSpace k :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval c))

noncomputable def coefficientLinearForms (k : Type u) [Field k]
    (c : Fin 3 × Fin 10 → k) (i : Fin 3) : polyGrading k 9 1 :=
  ⟨∑ j : Fin 10, MvPolynomial.C (c (i,j)) * MvPolynomial.X j,
    MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 (fun j _ =>
      (MvPolynomial.isHomogeneous_C (Fin 10) (c (i,j))).mul (MvPolynomial.isHomogeneous_X k j))⟩

/-- Literal smooth expected-dimensional locus; no invariant assertion is hidden in it. -/
def IsSmoothExpectedSection (k : Type u) [Field k] (c : Fin 3 × Fin 10 → k) : Prop :=
  let L := coefficientLinearForms k c
  let D := linearSectionIdeal k L
  LinearIndependent k L ∧ Smooth (D.subschemeι ≫ projToSpecCoeff k 9) ∧
    topologicalKrullDim D.subscheme = 3

/-- A nonempty actual coefficient-space open, stronger than a single smooth example. -/
def DegreeFiveParameterOpenStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ U : (coefficientSpace k).Opens,
      (∃ c : Fin 3 × Fin 10 → k,
        Set.range (coefficientPoint k c).base ⊆ (U : Set (coefficientSpace k))) ∧
      ∀ c : Fin 3 × Fin 10 → k,
        Set.range (coefficientPoint k c).base ⊆ (U : Set (coefficientSpace k)) ↔
          IsSmoothExpectedSection k c

end FanoThreefolds.PanelB

namespace FanoThreefolds.PanelB

/-- The native Plücker polarization on the rank-two quotient Grassmannian over the field. -/
noncomputable abbrev grassmannianPluckerLine (k : Type u) [Field k] :
    (Grassmannian.schemeOverRing 3 5 (.of k)).Modules :=
  (Scheme.Modules.pullback (Grassmannian.schemeOver.toIntegral 3 5 (Spec (.of k)) ≫
    Grassmannian.pluckerMap 3 5)).obj (projectiveSpaceAtUniverseTwistingSheaf (Grassmannian.pluckerDim 3 5) 1)

/-- The literal five quadrics in conventional coordinates model the polarized Grassmannian over k. -/
def PolarizedPluckerModelStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    let D := pluckerIdeal k
    ∃ e : D.subscheme ≅ Grassmannian.schemeOverRing 3 5 (.of k),
      e.hom ≫ (Grassmannian.schemeOver.over 3 5 (Spec (.of k))).hom =
        D.subschemeι ≫ projToSpecCoeff k 9 ∧
      Nonempty ((Scheme.Modules.pullback e.hom).obj (grassmannianPluckerLine k) ≅
        (Scheme.Modules.pullback D.subschemeι).obj (twistingSheaf (polyGrading k 9) 1))

end FanoThreefolds.PanelB

open FanoThreefolds.PanelB
set_option maxRecDepth 6000

namespace FanoThreefolds.PanelBAudit

@[instance_reducible] noncomputable local instance monoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

def ExpandedCompleteEmbedding : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (.of k)) [IsProjectiveVariety k p] [Smooth p]
    (dim : topologicalKrullDim X = 3) (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (inv : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L),
    Scheme.Modules.IsAmple X L → Nonempty (sheafDual (canonicalBundle p) ≅ L ⊗ L) →
    selfIntersectionNumber k p (𝟙 X) 3 dim.le L = 5 →
    Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass L inv)) →
    ∃ f : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6), IsClosedImmersion f ∧
      f ≫ projToSpecCoeff k 6 = p ∧ Nonempty ((Scheme.Modules.pullback f).obj
        (twistingSheaf (polyGrading k 6) 1) ≅ L) ∧
      Function.Bijective (pullbackSectionTop f (twistingSheaf (polyGrading k 6) 1))

def ExpandedRecognition : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (.of k)) [IsProjectiveVariety k p] [Smooth p]
    (dim : topologicalKrullDim X = 3) (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (inv : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L),
    Scheme.Modules.IsAmple X L → Nonempty (sheafDual (canonicalBundle p) ≅ L ⊗ L) →
    selfIntersectionNumber k p (𝟙 X) 3 dim.le L = 5 →
    Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass L inv)) →
    Module.finrank k (globalSectionsOverField k p L) = 7 ∧ PolarizationVeryAmple p L ∧
    ∃ f : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9), IsClosedImmersion f ∧
      f ≫ projToSpecCoeff k 9 = p ∧ Nonempty ((Scheme.Modules.pullback f).obj
        (twistingSheaf (polyGrading k 9) 1) ≅ L) ∧
      ∃ ℓ : Fin 3 → polyGrading k 9 1, LinearIndependent k ℓ ∧
        f.ker = (⨆ q : Fin 5, formIdeal k 2 (pluckerQuadrics k q)) ⊔
          ⨆ i : Fin 3, formIdeal k 1 (ℓ i)

def ExpandedInvariants {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) : Prop :=
  let p := f ≫ projToSpecCoeff k 9
  let T := fun n : ℤ => (Scheme.Modules.pullback f).obj (twistingSheaf (polyGrading k 9) n)
  let L := T 1
  let ω := canonicalBundle p
  let A := sheafDual ω
  IsProjectiveVariety k p ∧ Smooth p ∧ IsIntegral X ∧
    ∃ (dim : topologicalKrullDim X = 3) (_proper : IsProper p)
      (_L : Stacks.Ample.IsInvertibleModule X L) (_ω : Stacks.Ample.IsInvertibleModule X ω)
      (_A : Stacks.Ample.IsInvertibleModule X A),
    Nonempty (ω ≅ T (-2)) ∧ Nonempty (A ≅ L ⊗ L) ∧
    Scheme.Modules.IsAmple X L ∧ Scheme.Modules.IsAmple X A ∧
    selfIntersectionNumber k p (𝟙 X) 3 dim.le L = 5 ∧ selfIntersectionNumber k p (𝟙 X) 3 dim.le A = 40 ∧
    ∃ iL : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L,
      Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass L iL)) ∧ MMP.Mori.picardNumber p = 1 ∧
      Nonempty (A ≅ Stacks.SheafOfModules.schemeTensorPower X L iL 2) ∧
      ∀ r : ℤ, 0 < r → ∀ (M : X.Modules)
        (iM : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf M),
        Nonempty (A ≅ Stacks.SheafOfModules.schemeTensorPower X M iM r) → r ≤ 2

def ExpandedSupplied : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) [IsClosedImmersion f]
    (ℓ : Fin 3 → polyGrading k 9 1), LinearIndependent k ℓ →
    f.ker = (⨆ q : Fin 5, formIdeal k 2 (pluckerQuadrics k q)) ⊔ ⨆ i : Fin 3, formIdeal k 1 (ℓ i) →
    Smooth (f ≫ projToSpecCoeff k 9) → topologicalKrullDim X = 3 → ExpandedInvariants f

def ExpandedLocus : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ U : (Spec (.of (MvPolynomial (Fin 3 × Fin 10) k))).Opens,
      (∃ c : Fin 3 × Fin 10 → k, Set.range (coefficientPoint k c).base ⊆ (U : Set _)) ∧
      ∀ c : Fin 3 × Fin 10 → k, Set.range (coefficientPoint k c).base ⊆ (U : Set _) ↔
        let ℓ := coefficientLinearForms k c
        let Y := (pluckerIdeal k ⊔ ⨆ i : Fin 3, formIdeal k 1 (ℓ i))
        LinearIndependent k ℓ ∧ Smooth (Y.subschemeι ≫ projToSpecCoeff k 9) ∧
          topologicalKrullDim Y.subscheme = 3

def ExpandedExample : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ ℓ : Fin 3 → polyGrading k 9 1, LinearIndependent k ℓ ∧
      let D := (⨆ i : Fin 5, formIdeal k 2 (pluckerQuadrics k i)) ⊔
        ⨆ j : Fin 3, formIdeal k 1 (ℓ j)
      Nonempty D.subscheme ∧ Smooth (D.subschemeι ≫ projToSpecCoeff k 9) ∧
      topologicalKrullDim D.subscheme = 3 ∧ ExpandedInvariants D.subschemeι

example : DegreeFiveExampleStatement.{u} = ExpandedExample.{u} := rfl
example : DegreeFiveCompleteEmbeddingStatement.{u} = ExpandedCompleteEmbedding.{u} := rfl
example : PrimitiveDegreeFiveRecognitionStatement.{u} = ExpandedRecognition.{u} := rfl
example : SmoothDegreeFiveSectionStatement.{u} = ExpandedSupplied.{u} := rfl
example : DegreeFiveParameterOpenStatement.{u} = ExpandedLocus.{u} := rfl

def ExpandedGrassmannianComparison : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    let D := ⨆ a : Fin 5, formIdeal k 2 (pluckerQuadrics k a)
    ∃ e : D.subscheme ≅ Grassmannian.schemeOverRing 3 5 (.of k),
      e.hom ≫ (Grassmannian.schemeOver.over 3 5 (Spec (.of k))).hom =
        D.subschemeι ≫ projToSpecCoeff k 9 ∧
      Nonempty ((Scheme.Modules.pullback e.hom).obj
        ((Scheme.Modules.pullback (Grassmannian.schemeOver.toIntegral 3 5 (Spec (.of k)) ≫
          Grassmannian.pluckerMap 3 5)).obj (projectiveSpaceAtUniverseTwistingSheaf
            (Grassmannian.pluckerDim 3 5) 1)) ≅
        (Scheme.Modules.pullback D.subschemeι).obj (twistingSheaf (polyGrading k 9) 1))

example : PolarizedPluckerModelStatement.{u} = ExpandedGrassmannianComparison.{u} := rfl

end FanoThreefolds.PanelBAudit
