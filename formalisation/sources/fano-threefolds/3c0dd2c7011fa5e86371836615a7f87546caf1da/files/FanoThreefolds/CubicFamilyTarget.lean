import FanoThreefolds.PanelBRemainingProposals

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.SheafOfModules (schemeTensorPower)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelB.CubicFamily

/-- The complete accepted projective cubic-family endpoint, with its original scope. -/
def FullCubicFamilyTarget : Prop := CubicParameterFamilyStatement.{u}

/-- Literal independent expansion copied from the accepted production statement.
It retains the actual coefficient Proj, universal zero scheme and polarization. -/
def ExpandedFullCubicFamilyTarget : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ V : (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule CoefficientIndex k)).Opens,
      (∃ (Q : polyGrading k 4 3) (m : CoefficientIndex) (hm : Q.val.coeff m.2.val ≠ 0),
        (Points.coefficientPoint k (fun e => Q.val.coeff e.2.val) m hm ≫
          coefficientScalarMap k k) (IsLocalRing.closedPoint k) ∈ V) ∧
      SmoothOfRelativeDimension 3 (((universalIdeal k).subschemeι ≫ secondProjection k) ∣_ V) ∧
      IsProper (((universalIdeal k).subschemeι ≫ secondProjection k) ∣_ V) ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (Q : polyGrading K 4 3), Q.val ≠ 0 →
        (∃ m : CoefficientIndex,Q.val.coeff m.2.val ≠ 0) ∧
        ∀ (m : CoefficientIndex) (hm : Q.val.coeff m.2.val ≠ 0),
          let q := Points.coefficientPoint K (fun e => Q.val.coeff e.2.val) m hm ≫ coefficientScalarMap k K
          let inclusion := (cubicIdeal K Q).subschemeι
          let structureMap := inclusion ≫ projToSpecCoeff K 4
          ((q ≫ coefficientStructure k = Spec.map (CommRingCat.ofHom (algebraMap k K))) ∧
            ∃ g : (cubicIdeal K Q).subscheme ⟶ (universalIdeal k).subscheme,
              IsPullback g structureMap ((universalIdeal k).subschemeι ≫ secondProjection k) q ∧
              g ≫ (universalIdeal k).subschemeι ≫ firstProjection k = inclusion ≫ ambientScalarMap k K ∧
              Nonempty ((Scheme.Modules.pullback g).obj
                ((Scheme.Modules.pullback ((universalIdeal k).subschemeι ≫ firstProjection k)).obj
                  (twistingSheaf (polyGrading k 4) (1 : ℤ))) ≅
                (Scheme.Modules.pullback inclusion).obj (twistingSheaf (polyGrading K 4) (1 : ℤ)))) ∧
          (q (IsLocalRing.closedPoint K) ∈ V ↔ Smooth structureMap) ∧
          (∀ [IsAlgClosed K], q (IsLocalRing.closedPoint K) ∈ V →
            CubicThreefoldConclusion inclusion ∧
              (∃ h : Stacks.SheafOfModules.IsInvertible _ _ (restrictedTwist inclusion 1),
                Function.Bijective (zmultiplesHom _ ((cubicIdeal K Q).subscheme.picardClass
                  (restrictedTwist inclusion 1) h))) ∧
              MMP.Mori.picardNumber structureMap = 1 ∧
              ∃ h : Stacks.SheafOfModules.IsInvertible _ _ (restrictedTwist inclusion 1),
                Nonempty (sheafDual (canonicalBundle structureMap) ≅
                  schemeTensorPower (cubicIdeal K Q).subscheme (restrictedTwist inclusion 1) h 2) ∧
                ∀ n : ℤ, 0 < n → ∀ (L : (cubicIdeal K Q).subscheme.Modules)
                  (hL : Stacks.SheafOfModules.IsInvertible _ _ L),
                  Nonempty (sheafDual (canonicalBundle structureMap) ≅
                    schemeTensorPower (cubicIdeal K Q).subscheme L hL n) → n ≤ 2) ∧
          ∀ (P : polyGrading K 4 3) (m' : CoefficientIndex) (hm' : P.val.coeff m'.2.val ≠ 0)
            (unit : Kˣ), P.val = (unit : K) • Q.val →
            Points.coefficientPoint K (fun e => P.val.coeff e.2.val) m' hm' ≫ coefficientScalarMap k K = q

set_option maxRecDepth 8000 in
example : FullCubicFamilyTarget.{u} = ExpandedFullCubicFamilyTarget.{u} := rfl

set_option maxRecDepth 8000 in
example : FullCubicFamilyTarget.{u} = ExpandedParameterFamily.{u} := rfl

end FanoThreefolds.PanelB.CubicFamily
