import FanoThreefolds.NativeIndexOneRecognitionTarget
import FanoThreefolds.PanelGRegularCutTarget

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u
namespace FanoThreefolds.PanelE.IndexOneRecognition

/- The right sides below use the independently audited geometry of the
individual genera, without their numerical premises. All ten are evaluated
at the same structure morphism in the final disjunction. -/
namespace Geometry

section
attribute [local instance] sexticLineInvertible doubleSolidTwistInvertible MvPolynomial.gradedAlgebra

noncomputable abbrev sexticEquationIdeal {K : Type u} [Field K] (q : polyGrading K 3 6) :=
  zeroScheme (AlgebraicGeometry.Proj (polyGrading K 3)) (twistingSheaf (polyGrading K 3) 6)
    (degreeSection (polyGrading K 3) 6 q)

def ExpandedSexticAlgebra {K : Type u} [Field K] {Y : Scheme.{u}}
    (f : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 3)) (q : polyGrading K 3 6) : Prop :=
  let P := AlgebraicGeometry.Proj (polyGrading K 3)
  let N : P.Modules := twistingSheaf (polyGrading K 3) (-3)
  ∃ i : N ⟶ (Scheme.Modules.pushforward f).obj (_root_.SheafOfModules.unit Y.ringCatSheaf),
    (∀ U : P.Opens, Function.Bijective (fun a : Γ(P, U) × Γ(N, U) =>
      f.app U a.1 + doubleCoverSectionFunction f i U a.2)) ∧
    ∀ (U : P.Opens) (x y : Γ(N, U)), doubleCoverSectionFunction f i U x *
      doubleCoverSectionFunction f i U y = f.app U (sexticOddProduct q U x y)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
def genusTwo {K : Type u} [Field K] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of K)) : Prop :=
  let L : Y.Modules := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
    (Scheme.Hom.relativeDifferentialForms g 3)
  Module.finrank K (globalSectionsOverField K g L) = 4 ∧
  (∀ (y : Y) (v : TopCat.Presheaf.stalk (C := Ab.{u}) L.presheaf y),
    ∃ (S : Finset (Γ(L, ⊤))) (a : Γ(L, ⊤) → Y.presheaf.stalk y),
      v = ∑ t ∈ S, a t • (L.presheaf.Γgerm y).hom t) ∧
  ∃ f : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 3),
    (f ≫ projToSpecCoeff K 3 = g ∧
      Nonempty ((Scheme.Modules.pullback f).obj (twistingSheaf (polyGrading K 3) 1) ≅ L) ∧
      Function.Bijective (pullbackSectionTop f (twistingSheaf (polyGrading K 3) 1)) ∧
      IsFinite f ∧ Flat f ∧ Stacks.Morphisms.IsFiniteLocallyFreeOfRank f 2) ∧
    ∃ q : polyGrading K 3 6, (q : MvPolynomial (Fin 4) K) ≠ 0 ∧
      Smooth ((sexticEquationIdeal q).subschemeι ≫ projToSpecCoeff K 3) ∧
      MMP.Mori.zeroSchemeIdeal (doubleSolidTwist K (-3)) 2 (sexticPairing q) = sexticEquationIdeal q ∧
      ExpandedSexticAlgebra f q ∧
      ∃ e : Y ≅ MMP.Mori.cyclicCover (doubleSolidTwist K (-3)) 2 (sexticPairing q),
        e.hom ≫ MMP.Mori.cyclicCoverToBase (doubleSolidTwist K (-3)) 2 (sexticPairing q) = f

end

section
attribute [local instance] MvPolynomial.gradedAlgebra PanelG.RegularCut.cutBaseInvertible
attribute [local instance] doubleQuadricTwistInvertible doubleQuadricCyclicInvertible

variable {K : Type u} [Field K] {Z : Scheme.{u}}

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

def genusThree (f : Z ⟶ Spec (.of K)) : Prop :=
  ∃ j : Z ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 5) K),
    IsFinite j ∧ ExpandedSystem f j ∧
    ((IsClosedImmersion j ∧ ∃ F : MvPolynomial.homogeneousSubmodule (Fin 5) K 4,
      (F : MvPolynomial (Fin 5) K) ≠ 0 ∧
      j.ker = zeroScheme (AlgebraicGeometry.Proj (polyGrading K 4)) (twistingSheaf (polyGrading K 4) 4) (degreeSection (polyGrading K 4) 4 F)) ∨
      ExpandedDoubleCover j)

def genusFour (f : Z ⟶ Spec (.of K)) : Prop :=
  ∃ j : Z ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 6) K),
    IsClosedImmersion j ∧ ExpandedSystem f j ∧
    ∃ (q : MvPolynomial.homogeneousSubmodule (Fin 6) K 2)
      (c : MvPolynomial.homogeneousSubmodule (Fin 6) K 3),
      RingTheory.Sequence.IsRegular (MvPolynomial (Fin 6) K) [q.val,c.val] ∧
      j.ker = zeroScheme (AlgebraicGeometry.Proj (polyGrading K 5)) (twistingSheaf (polyGrading K 5) 2) (degreeSection (polyGrading K 5) 2 q) ⊔
        zeroScheme (AlgebraicGeometry.Proj (polyGrading K 5)) (twistingSheaf (polyGrading K 5) 3) (degreeSection (polyGrading K 5) 3 c)

def genusFive (f : Z ⟶ Spec (.of K)) : Prop :=
  ∃ j : Z ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 7) K),
    IsClosedImmersion j ∧ ExpandedSystem f j ∧
    ∃ q r t : MvPolynomial.homogeneousSubmodule (Fin 7) K 2,
      RingTheory.Sequence.IsRegular (MvPolynomial (Fin 7) K) [q.val,r.val,t.val] ∧
      j.ker = zeroScheme (AlgebraicGeometry.Proj (polyGrading K 6)) (twistingSheaf (polyGrading K 6) 2) (degreeSection (polyGrading K 6) 2 q) ⊔
        zeroScheme (AlgebraicGeometry.Proj (polyGrading K 6)) (twistingSheaf (polyGrading K 6) 2) (degreeSection (polyGrading K 6) 2 r) ⊔
        zeroScheme (AlgebraicGeometry.Proj (polyGrading K 6)) (twistingSheaf (polyGrading K 6) 2) (degreeSection (polyGrading K 6) 2 t)

end

section
attribute [local instance] MvPolynomial.gradedAlgebra PanelG.RegularCut.cutBaseInvertible
  FanoThreefolds.recognitionDivisorInvertible

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
def genusSix {K : Type u} [Field K] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of K)) : Prop :=
    let M := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms p 3)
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

end

section
attribute [local instance] MvPolynomial.gradedAlgebra PanelG.RegularCut.cutBaseInvertible

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
def genusSeven {K : Type u} [Field K] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of K)) : Prop :=
    let M := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms p 3)
    let q (i j : Fin 16) : polyGrading K 15 2 :=
      ⟨MvPolynomial.X i * MvPolynomial.X j,
        (MvPolynomial.isHomogeneous_X K i).mul (MvPolynomial.isHomogeneous_X K j)⟩
    let equations : Fin 10 → polyGrading K 15 2 :=
      ![q 0 11 - (q 5 10 - q 6 9 + q 7 8),
        q 0 12 + (q 2 10 - q 3 9 + q 4 8),
        q 0 13 - (q 1 10 - q 3 7 + q 4 6),
        q 0 14 + (q 1 9 - q 2 7 + q 4 5),
        q 0 15 - (q 1 8 - q 2 6 + q 3 5),
        q 1 12 + q 2 13 + q 3 14 + q 4 15,
        -(q 1 11) + q 5 13 + q 6 14 + q 7 15,
        -(q 2 11) - q 5 12 + q 8 14 + q 9 15,
        -(q 3 11) - q 6 12 - q 8 13 + q 10 15,
        -(q 4 11) - q 7 12 - q 9 13 - q 10 14]
    let S : (AlgebraicGeometry.Proj (polyGrading K 15)).IdealSheafData :=
      ⨆ i : Fin 10, zeroScheme (AlgebraicGeometry.Proj (polyGrading K 15))
        (twistingSheaf (polyGrading K 15) 2) (degreeSection (polyGrading K 15) 2 (equations i))
    ∃ (f : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 8))
      (e : AlgebraicGeometry.Proj (polyGrading K 8) ⟶ AlgebraicGeometry.Proj (polyGrading K 15))
      (g : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 15))
      (B : Fin 7 → polyGrading K 15 1),
      IsClosedImmersion f ∧
      (f ≫ projToSpecCoeff K 8 = p ∧
       Nonempty ((Scheme.Modules.pullback f).obj (twistingSheaf (polyGrading K 8) 1) ≅ M) ∧
       Function.Bijective (pullbackSectionTop f (twistingSheaf (polyGrading K 8) 1))) ∧
      LinearIndependent K B ∧
      (IsClosedImmersion e ∧ e ≫ projToSpecCoeff K 15 = projToSpecCoeff K 8 ∧
       e.ker = (⨆ t : Fin 7, zeroScheme (AlgebraicGeometry.Proj (polyGrading K 15))
         (twistingSheaf (polyGrading K 15) 1) (degreeSection (polyGrading K 15) 1 (B t))) ∧
       Nonempty ((Scheme.Modules.pullback e).obj (twistingSheaf (polyGrading K 15) 1) ≅
         twistingSheaf (polyGrading K 8) 1)) ∧ f ≫ e = g ∧
      IsClosedImmersion g ∧ g ≫ projToSpecCoeff K 15 = p ∧
      g.ker = S ⊔ (⨆ t : Fin 7, zeroScheme (AlgebraicGeometry.Proj (polyGrading K 15))
        (twistingSheaf (polyGrading K 15) 1) (degreeSection (polyGrading K 15) 1 (B t))) ∧
      g.ker = S ⊔ e.ker ∧
      Nonempty ((Scheme.Modules.pullback g).obj (twistingSheaf (polyGrading K 15) 1) ≅ M) ∧
      Function.Surjective (pullbackSectionTop g (twistingSheaf (polyGrading K 15) 1)) ∧
      ∀ F : polyGrading K 15 1,
        pullbackSectionTop g (twistingSheaf (polyGrading K 15) 1)
          (degreeSection (polyGrading K 15) 1 F) = 0 ↔ F ∈ Submodule.span K (Set.range B)

end

section
open API20261208.GenusEight
attribute [local instance] MvPolynomial.gradedAlgebra PanelG.RegularCut.cutBaseInvertible

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
def genusEight {K : Type u} [Field K] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of K)) : Prop :=
    let M := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms p 3)
    let Q : Fin 15 → polyGrading K 14 2 :=
      ![threeTermQuadric K 0 9 1 6 2 5, threeTermQuadric K 0 10 1 7 3 5,
        threeTermQuadric K 0 11 1 8 4 5, threeTermQuadric K 0 12 2 7 3 6,
        threeTermQuadric K 0 13 2 8 4 6, threeTermQuadric K 0 14 3 8 4 7,
        threeTermQuadric K 1 12 2 10 3 9, threeTermQuadric K 1 13 2 11 4 9,
        threeTermQuadric K 1 14 3 11 4 10, threeTermQuadric K 2 14 3 13 4 12,
        threeTermQuadric K 5 12 6 10 7 9, threeTermQuadric K 5 13 6 11 8 9,
        threeTermQuadric K 5 14 7 11 8 10, threeTermQuadric K 6 14 7 13 8 12,
        threeTermQuadric K 9 14 10 13 11 12]
    ∃ (f : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 9))
      (e : AlgebraicGeometry.Proj (polyGrading K 9) ⟶ AlgebraicGeometry.Proj (polyGrading K 14))
      (g : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 14))
      (B : Fin 5 → polyGrading K 14 1),
      IsClosedImmersion f ∧
      (f ≫ projToSpecCoeff K 9 = p ∧
       Nonempty ((Scheme.Modules.pullback f).obj (twistingSheaf (polyGrading K 9) 1) ≅ M) ∧
       Function.Bijective (pullbackSectionTop f (twistingSheaf (polyGrading K 9) 1))) ∧
      LinearIndependent K B ∧
      (IsClosedImmersion e ∧ e ≫ projToSpecCoeff K 14 = projToSpecCoeff K 9 ∧
       e.ker = (⨆ t, zeroScheme (AlgebraicGeometry.Proj (polyGrading K 14)) (twistingSheaf (polyGrading K 14) 1)
         (degreeSection (polyGrading K 14) 1 (B t))) ∧
       Nonempty ((Scheme.Modules.pullback e).obj (twistingSheaf (polyGrading K 14) 1) ≅
         twistingSheaf (polyGrading K 9) 1)) ∧ f ≫ e = g ∧
      IsClosedImmersion g ∧ g ≫ projToSpecCoeff K 14 = p ∧
      g.ker = (⨆ t, zeroScheme (AlgebraicGeometry.Proj (polyGrading K 14)) (twistingSheaf (polyGrading K 14) 2)
          (degreeSection (polyGrading K 14) 2 (Q t))) ⊔
        (⨆ t, zeroScheme (AlgebraicGeometry.Proj (polyGrading K 14)) (twistingSheaf (polyGrading K 14) 1)
          (degreeSection (polyGrading K 14) 1 (B t))) ∧
      g.ker = (Frame.immersion K).ker ⊔ e.ker ∧
      Nonempty ((Scheme.Modules.pullback g).obj (twistingSheaf (polyGrading K 14) 1) ≅ M) ∧
      Function.Surjective (pullbackSectionTop g (twistingSheaf (polyGrading K 14) 1)) ∧
      ∀ F : polyGrading K 14 1,
        pullbackSectionTop g (twistingSheaf (polyGrading K 14) 1)
          (degreeSection (polyGrading K 14) 1 F) = 0 ↔ F ∈ Submodule.span K (Set.range B)

end

section
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
attribute [local instance] MvPolynomial.gradedAlgebra PanelG.RegularCut.cutBaseInvertible
attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
def genusNine {K : Type u} [Field K] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of K)) : Prop :=
    let M := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms p 3)
    ∃ (f : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 10))
      (e : AlgebraicGeometry.Proj (polyGrading K 10) ⟶ AlgebraicGeometry.Proj (polyGrading K 13))
      (g : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 13))
      (B : Fin 3 → polyGrading K 13 1),
      IsClosedImmersion f ∧
      (f ≫ projToSpecCoeff K 10 = p ∧
       Nonempty ((Scheme.Modules.pullback f).obj (twistingSheaf (polyGrading K 10) 1) ≅ M) ∧
       Function.Bijective (pullbackSectionTop f (twistingSheaf (polyGrading K 10) 1))) ∧
      LinearIndependent K B ∧
      (IsClosedImmersion e ∧ e ≫ projToSpecCoeff K 13 = projToSpecCoeff K 10 ∧
       e.ker = (⨆ t : Fin 3, zeroScheme (AlgebraicGeometry.Proj (polyGrading K 13))
         (twistingSheaf (polyGrading K 13) 1) (degreeSection (polyGrading K 13) 1 (B t))) ∧
       Nonempty ((Scheme.Modules.pullback e).obj (twistingSheaf (polyGrading K 13) 1) ≅
         twistingSheaf (polyGrading K 10) 1)) ∧ f ≫ e = g ∧
      IsClosedImmersion g ∧ g ≫ projToSpecCoeff K 13 = p ∧
      g.ker = (Grassmannian.pluckerMap.{u} 3 6).ker.comap (GenusNine.toOrderedPlucker K) ⊔
        (⨆ t : Fin 3, zeroScheme (AlgebraicGeometry.Proj (polyGrading K 13))
          (twistingSheaf (polyGrading K 13) 1) (degreeSection (polyGrading K 13) 1 (B t))) ∧
      g.ker = (Grassmannian.pluckerMap.{u} 3 6).ker.comap
        ((polynomialComparison K 13).iso.inv ≫
          projectiveSpaceOver.toIntegralAtUniverse 13 (Spec (.of K)) ≫
          GenusNine.primitiveEmbedding (ULift.{u} ℤ)) ⊔ e.ker ∧
      Nonempty ((Scheme.Modules.pullback g).obj (twistingSheaf (polyGrading K 13) 1) ≅ M) ∧
      Function.Surjective (pullbackSectionTop g (twistingSheaf (polyGrading K 13) 1)) ∧
      ∀ F : polyGrading K 13 1,
        pullbackSectionTop g (twistingSheaf (polyGrading K 13) 1)
          (degreeSection (polyGrading K 13) 1 F) = 0 ↔ F ∈ Submodule.span K (Set.range B)

end

section
attribute [local instance] MvPolynomial.gradedAlgebra PanelG.RegularCut.cutBaseInvertible

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
def genusTen {K : Type u} [Field K] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of K)) : Prop :=
    let M := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms p 3)
    let z : Fin 14 → polyGrading K 13 1 :=
      fun t => ⟨MvPolynomial.X t, MvPolynomial.isHomogeneous_X K t⟩
    let matrix : Fin 7 → Fin 7 → polyGrading K 13 1 :=
      ![![0, -z 9, z 10, -z 11, z 6, -z 7, z 8],
        ![z 9, 0, z 8, z 7, z 12, z 0, z 1],
        ![-z 10, -z 8, 0, z 6, z 2, z 13, z 3],
        ![z 11, -z 7, -z 6, 0, z 4, z 5, -(z 12 + z 13)],
        ![-z 6, -z 12, -z 2, -z 4, 0, z 11, z 10],
        ![z 7, -z 0, -z 13, -z 5, -z 11, 0, z 9],
        ![-z 8, -z 1, -z 3, z 12 + z 13, -z 10, -z 9, 0]]
    let product (u v : polyGrading K 13 1) : polyGrading K 13 2 :=
      ⟨u.val * v.val, u.property.mul v.property⟩
    let pf (a b c d : Fin 7) :=
      product (matrix a b) (matrix c d) - product (matrix a c) (matrix b d) + product (matrix a d) (matrix b c)
    let equations : Fin 35 → polyGrading K 13 2 :=
      ![pf 0 1 2 3, pf 0 1 2 4, pf 0 1 2 5, pf 0 1 2 6, pf 0 1 3 4,
        pf 0 1 3 5, pf 0 1 3 6, pf 0 1 4 5, pf 0 1 4 6, pf 0 1 5 6,
        pf 0 2 3 4, pf 0 2 3 5, pf 0 2 3 6, pf 0 2 4 5, pf 0 2 4 6,
        pf 0 2 5 6, pf 0 3 4 5, pf 0 3 4 6, pf 0 3 5 6, pf 0 4 5 6,
        pf 1 2 3 4, pf 1 2 3 5, pf 1 2 3 6, pf 1 2 4 5, pf 1 2 4 6,
        pf 1 2 5 6, pf 1 3 4 5, pf 1 3 4 6, pf 1 3 5 6, pf 1 4 5 6,
        pf 2 3 4 5, pf 2 3 4 6, pf 2 3 5 6, pf 2 4 5 6, pf 3 4 5 6]
    let adj : (AlgebraicGeometry.Proj (polyGrading K 13)).IdealSheafData :=
      ⨆ t : Fin 35, zeroScheme (AlgebraicGeometry.Proj (polyGrading K 13))
        (twistingSheaf (polyGrading K 13) 2) (degreeSection (polyGrading K 13) 2 (equations t))
    ∃ (f : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 11))
      (e : AlgebraicGeometry.Proj (polyGrading K 11) ⟶ AlgebraicGeometry.Proj (polyGrading K 13))
      (g : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 13))
      (B : Fin 2 → polyGrading K 13 1),
      IsClosedImmersion f ∧
      (f ≫ projToSpecCoeff K 11 = p ∧
       Nonempty ((Scheme.Modules.pullback f).obj (twistingSheaf (polyGrading K 11) 1) ≅ M) ∧
       Function.Bijective (pullbackSectionTop f (twistingSheaf (polyGrading K 11) 1))) ∧
      LinearIndependent K B ∧
      (IsClosedImmersion e ∧ e ≫ projToSpecCoeff K 13 = projToSpecCoeff K 11 ∧
       e.ker = (⨆ t : Fin 2, zeroScheme (AlgebraicGeometry.Proj (polyGrading K 13))
         (twistingSheaf (polyGrading K 13) 1) (degreeSection (polyGrading K 13) 1 (B t))) ∧
       Nonempty ((Scheme.Modules.pullback e).obj (twistingSheaf (polyGrading K 13) 1) ≅
         twistingSheaf (polyGrading K 11) 1)) ∧ f ≫ e = g ∧
      IsClosedImmersion g ∧ g ≫ projToSpecCoeff K 13 = p ∧
      g.ker = adj ⊔
        (⨆ t : Fin 2, zeroScheme (AlgebraicGeometry.Proj (polyGrading K 13))
          (twistingSheaf (polyGrading K 13) 1) (degreeSection (polyGrading K 13) 1 (B t))) ∧
      g.ker = adj ⊔ e.ker ∧
      Nonempty ((Scheme.Modules.pullback g).obj (twistingSheaf (polyGrading K 13) 1) ≅ M) ∧
      Function.Surjective (pullbackSectionTop g (twistingSheaf (polyGrading K 13) 1)) ∧
      ∀ F : polyGrading K 13 1,
        pullbackSectionTop g (twistingSheaf (polyGrading K 13) 1)
          (degreeSection (polyGrading K 13) 1 F) = 0 ↔ F ∈ Submodule.span K (Set.range B)

end

section
attribute [local instance] MvPolynomial.gradedAlgebra PanelG.RegularCut.cutBaseInvertible

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
def genusTwelve {K : Type u} [Field K] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of K)) : Prop :=
    let M := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms p 3)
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

end

end Geometry

/-- An independent statement in terms of the top forms, the rank of the
real numerical cycle quotient, the actual intersection product and the
equations and maps on the supplied scheme. -/
def ExpandedIndexOneRecognitionStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (p : Y ⟶ Spec (.of K)) [IsProjectiveVariety K p] [Smooth p]
    (h : topologicalKrullDim Y = 3),
    let M := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms p 3)
    letI line : Stacks.Ample.IsInvertibleModule Y M := PanelG.threefoldAnticanonicalInvertible p h
    let i := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ M).2 line
    Scheme.Modules.IsAmple Y M →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ p ⧸ MMP.Mori.OneCycle.numericallyTrivial p)).toENat = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ D : Y.picardGroup, Y.picardClass M i = n • D} 1 →
    let d : ℤ := (Module.finrank K (globalSectionsOverField K p M) : ℤ) - 2
    Function.Bijective (zmultiplesHom Y.picardGroup (Y.picardClass M i)) ∧
    FiniteDimensional K (globalSectionsOverField K p M) ∧
    intersectionNumber K p (𝟙 Y) 3 h.le (fun _ : Fin 3 => M) = 2 * d - 2 ∧
    (Module.finrank K (globalSectionsOverField K p M) : ℤ) = d + 2 ∧
    2 ≤ d ∧ d ≤ 12 ∧ d ≠ 11 ∧
    (d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 12) ∧
    ((d = 2 ∧ Geometry.genusTwo p) ∨
     (d = 3 ∧ Geometry.genusThree p) ∨
     (d = 4 ∧ Geometry.genusFour p) ∨
     (d = 5 ∧ Geometry.genusFive p) ∨
     (d = 6 ∧ Geometry.genusSix p) ∨
     (d = 7 ∧ Geometry.genusSeven p) ∨
     (d = 8 ∧ Geometry.genusEight p) ∨
     (d = 9 ∧ Geometry.genusNine p) ∨
     (d = 10 ∧ Geometry.genusTen p) ∨
     (d = 12 ∧ Geometry.genusTwelve p))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem indexOneRecognition_contract_eq :
    IndexOneRecognitionStatement.{u} = ExpandedIndexOneRecognitionStatement.{u} := rfl

#check IndexOneRecognitionStatement.{u}
#check ExpandedIndexOneRecognitionStatement.{u}
#print axioms indexOneRecognition_contract_eq

end FanoThreefolds.PanelE.IndexOneRecognition
