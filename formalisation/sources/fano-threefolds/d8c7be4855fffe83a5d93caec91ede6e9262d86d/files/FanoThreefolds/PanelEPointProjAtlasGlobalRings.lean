import FanoThreefolds.PanelEPointProjAtlasGlobalLocal
import FanoThreefolds.PanelEPointProjAtlasOverlaps
import Mathlib.RingTheory.RingHom.FiniteType

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
open Stacks.HomogeneousIdeal Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

namespace FanoThreefolds.PanelE.PointProjAtlas

universe u v

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
variable {k : Type u} [Field k] {n m : ℕ}
  (d : Fin m → ℕ) (F : ∀ l, polyGrading k n (d l))

abbrev atlasScheme := AlgebraicGeometry.Proj (quotientGrading (equationsIdeal d F))
abbrev atlasInclusion : atlasScheme d F ⟶ AlgebraicGeometry.Proj (polyGrading k n) :=
  quotientInclusion (equationsIdeal d F)
abbrev atlasStructure : atlasScheme d F ⟶ Spec (.of k) := atlasInclusion d F ≫ projToSpecCoeff k n
abbrev atlasOpen (i : Fin (n+1)) := subschemeChart (atlasInclusion d F) i

attribute [local instance] chartAlgebra overlapAlgebra

theorem chartAlgebra_structure (a : Fin (n+1)) :
    chartAlgebra d F a = (openCoeffHom (atlasStructure d F) (atlasOpen d F a)).hom.toAlgebra :=
  Algebra.algebra_ext _ _ (chartAlgebra_overField d F a)

theorem overlapAlgebra_structure (a b : Fin (n+1)) :
    overlapAlgebra d F a b =
      (openCoeffHom (atlasStructure d F) (atlasOpen d F a ⊓ atlasOpen d F b)).hom.toAlgebra := by
  refine Algebra.algebra_ext _ _ fun c => ?_
  change leftRes (atlasInclusion d F) a b (algebraMap k (chartSections d F a) c) =
    openCoeffHom (atlasStructure d F) (atlasOpen d F a ⊓ atlasOpen d F b) c
  exact (congrArg (leftRes (atlasInclusion d F) a b) (chartAlgebra_overField d F a c)).trans
    (sectionsScalars_restrict k (atlasStructure d F) (inf_le_left : atlasOpen d F a ⊓ atlasOpen d F b ≤ _) c)

theorem atlasOpen_finiteType (a : Fin (n+1)) :
    (openCoeffHom (atlasStructure d F) (atlasOpen d F a)).hom.FiniteType := by
  change @Algebra.FiniteType k (chartSections d F a) _ _
    (openCoeffHom (atlasStructure d F) (atlasOpen d F a)).hom.toAlgebra
  rw [← chartAlgebra_structure]
  exact (inferInstance : Algebra.FiniteType k (MvPolynomial (Fin n) k ⧸ chartEquations d F a)).equiv
    (chartSectionsAlgEquiv d F a)

theorem atlasOverlap_finiteType (a b : Fin (n+1)) :
    (openCoeffHom (atlasStructure d F) (atlasOpen d F a ⊓ atlasOpen d F b)).hom.FiniteType := by
  let s := atlasStructure d F
  let j := atlasInclusion d F
  let U := atlasOpen d F a
  let W := U ⊓ atlasOpen d F b
  let A := Γ(atlasScheme d F,U)
  let B := Γ(atlasScheme d F,W)
  letI : Algebra k A := (openCoeffHom s U).hom.toAlgebra
  letI : Algebra k B := (openCoeffHom s W).hom.toAlgebra
  letI : Algebra A B := (leftRes j a b).toAlgebra
  letI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun c =>
    (sectionsScalars_restrict k s (inf_le_left : W ≤ U) c).symm
  letI : IsLocalization.Away (coordRatio j a b) B := (overlap_localizations j a b).1
  exact Algebra.FiniteType.trans (R := k) (S := A) (A := B)
    (show Algebra.FiniteType k A from atlasOpen_finiteType d F a)
    (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (coordRatio j a b)) B)

variable (K : Type v) [Field K] [Algebra k K]

def atlasPieceRingChange (a : Fin (n+1)) :
    openRingChange (atlasStructure d F) (atlasStructure d (extendForms d F (algebraMap k K)))
      (atlasOpen d F a) (atlasOpen d (extendForms d F (algebraMap k K)) a) :=
  (CoefficientChange.recast (chartAlgebra_structure d F a)
    (chartAlgebra_structure d (extendForms d F (algebraMap k K)) a) (chartScalarExtension d F K a)).choose

theorem atlasPieceRingChange_map (a : Fin (n+1)) :
    CoefficientChange.ringMap (atlasPieceRingChange d F K a) = chartCoeffMap d F K a :=
  (CoefficientChange.recast (chartAlgebra_structure d F a)
    (chartAlgebra_structure d (extendForms d F (algebraMap k K)) a) (chartScalarExtension d F K a)).choose_spec

/-- One coefficient comparison on each overlap works with the named comparisons
on the two charts, all written with the actual scheme-induced field actions. -/
theorem exists_atlasOverlapChange (a b : Fin (n+1)) :
    let G := extendForms d F (algebraMap k K)
    let j := atlasInclusion d F
    let i := atlasInclusion d G
    ∃ v : openRingChange (atlasStructure d F) (atlasStructure d G)
        (atlasOpen d F a ⊓ atlasOpen d F b) (atlasOpen d G a ⊓ atlasOpen d G b),
      (∀ x, CoefficientChange.ringMap v (leftRes j a b x) =
        leftRes i a b (CoefficientChange.ringMap (atlasPieceRingChange d F K a) x)) ∧
      (∀ x, CoefficientChange.ringMap v (rightRes j a b x) =
        rightRes i a b (CoefficientChange.ringMap (atlasPieceRingChange d F K b) x)) := by
  intro G j i
  obtain ⟨old,l,r⟩ := exists_overlapScalarExtension d F K a b
  obtain ⟨v,hv⟩ := CoefficientChange.recast (overlapAlgebra_structure d F a b)
    (overlapAlgebra_structure d G a b) old
  refine ⟨v,fun x => ?_,fun x => ?_⟩
  · rw [hv,atlasPieceRingChange_map]
    exact l x
  · rw [hv,atlasPieceRingChange_map]
    exact r x

end FanoThreefolds.PanelE.PointProjAtlas
