import FanoThreefolds.NativeGenusBoundExceptionalPlane
import FanoThreefolds.NativeGenusBoundSectionCost
import FanoThreefolds.PanelEPointResiduals
import FanoThreefolds.PanelECompleteSystem
import FanoThreefolds.PanelGRegularCutTarget
import StacksFrontier.AlgebraicGeometry.EulerCharIso.SchemeIsoDegree
import StacksFrontier.AlgebraicGeometry.Picard.GaloisDescent.Pullback
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.PicardChart.Basic

open AlgebraicGeometry CategoryTheory
open Stacks.Divisors (IsEffectiveCartierDivisor picardClass)
open Stacks.Picard (schemePullbackClass schemePullbackClassHom schemePullbackClass_comp)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.ProjectiveSpace.Cohomology

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point
open Flag

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}}

theorem pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) (a : Z.picardGroup) :
    schemePullbackClassHom f (schemePullbackClassHom g a) = schemePullbackClassHom (f ≫ g) a :=
  schemePullbackClass_comp f g a

theorem sections_iso (s : Y ⟶ Spec (.of k)) (f : X ⟶ Y) [IsIso f] (a : Y.picardGroup) :
    sections (f ≫ s) (schemePullbackClassHom f a) = sections s a := by
  obtain ⟨L,hl,rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq Y.presheaf Y.ringCatIsSheaf a
  let M : Y.Modules := L
  exact (sections_pullback s f M (inv := hl.toAlgebraicGeometry)).trans
    ((congrArg (fun n : ℕ => (n : ℤ)) (finrank_cohomologyOverField_pullback k f s M 0)).trans
      (sections_class s M hl).symm)

/-- Pullback to a modification with trivial structure-sheaf pushforward
preserves the full space of sections, measured over the original field. -/
theorem sections_modification (s : Y ⟶ Spec (.of k)) (f : X ⟶ Y) [IsIso f.c]
    (a : Y.picardGroup) :
    sections (f ≫ s) (schemePullbackClassHom f a) = sections s a := by
  obtain ⟨L,hl,rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq Y.presheaf Y.ringCatIsSheaf a
  let M : Y.Modules := L
  letI invM : Stacks.Ample.IsInvertibleModule Y M := hl.toAlgebraicGeometry
  let N := (Scheme.Modules.pullback f).obj M
  have bij : Function.Bijective (recognitionRestriction s M f) :=
    Scheme.Modules.bijective_pullbackGlobalSection_of_isIso_c f M
  have rank := (LinearEquiv.ofBijective (recognitionRestriction s M f) bij).finrank_eq
  refine (sections_pullback s f M (inv := invM)).trans ?_
  exact (congrArg (fun n : ℕ => (n : ℤ))
    ((finrank_globalSectionsOverField k (f ≫ s) N).symm.trans rank.symm)).trans
      (sections_global s M hl).symm

theorem planeTwistInv (k : Type u) [Field k] (d : ℤ) :
    Stacks.SheafOfModules.IsInvertible (AlgebraicGeometry.Proj (polyGrading k 2)).presheaf
      (AlgebraicGeometry.Proj (polyGrading k 2)).ringCatIsSheaf (twistingSheaf (polyGrading k 2) d) :=
  (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2
    (PanelG.RegularCut.cutBaseInvertible k 2 d)

noncomputable abbrev planeTwistClass (k : Type u) [Field k] (d : ℤ) :=
  (AlgebraicGeometry.Proj (polyGrading k 2)).picardClass (twistingSheaf (polyGrading k 2) d)
    (planeTwistInv k d)

theorem plane_sections (k : Type u) [Field k] :
    sections (projToSpecCoeff k 2) 0 = 1 ∧
    sections (projToSpecCoeff k 2) (planeTwistClass k 1) = 3 := by
  let q := projToSpecCoeff k 2
  let P := AlgebraicGeometry.Proj (polyGrading k 2)
  let T : ℤ → P.Modules := twistingSheaf (polyGrading k 2)
  have count (n : ℤ) (lo : 0 ≤ n) :
      sections q (planeTwistClass k n) = ((3+n.toNat-1).choose n.toNat : ℕ) := by
    refine (sections_class q (T n) (planeTwistInv k n)).trans (congrArg (fun d : ℕ => (d : ℤ)) ?_)
    refine (cohomologyOverFieldIsoRestrictScalarsCoeffScalar k 2 (T n) 0).toLinearEquiv.finrank_eq.trans ?_
    change Module.finrank k (twistCohomology k 2 n 0) = _
    rw [(twistCohomologyIsoHomogeneous k 2 n lo).toLinearEquiv.finrank_eq,
      MvPolynomial.finrank_homogeneousSubmodule,Fintype.card_fin]
  have z : planeTwistClass k 0 = 0 := (P.picardClass_eq_zero_iff (T 0) (planeTwistInv k 0)).2
    ⟨Stacks.AlgebraicGeometry.ProjEulerSequence.twistingSheafZeroIsoUnit (polyGrading k 2)⟩
  exact ⟨(congrArg (sections q) z.symm).trans ((count 0 (by decide)).trans (by decide)),
    (count 1 (by decide)).trans (by decide)⟩

/-- The pullback of any class from the threefold restricts trivially to
the exceptional plane. The exceptional class restricts to minus a line. -/
theorem plane_classes (p : Spec (.of k) ⟶ Y)
    (j : AlgebraicGeometry.Proj (polyGrading k 2) ⟶ blowUp p.ker)
    (tri : j ≫ blowUpToBase p.ker = projToSpecCoeff k 2 ≫ p)
    (twist : (Scheme.Modules.pullback j).obj (exceptionalIdealModule p.ker) ≅
      twistingSheaf (polyGrading k 2) 1) (a : Y.picardGroup) :
    schemePullbackClassHom j (schemePullbackClassHom (blowUpToBase p.ker) a) = 0 ∧
    schemePullbackClassHom j (picardClass (exceptionalIdeal p.ker)) = -planeTwistClass k 1 := by
  let E := exceptionalIdeal p.ker
  let T := twistingSheaf (polyGrading k 2) 1
  constructor
  · letI : Subsingleton (Spec (.of k)).picardGroup :=
      Stacks.ProjectiveSpace.PicardChart.subsingleton_picardGroup_spectrum k
    have z : schemePullbackClassHom p a = 0 := Subsingleton.elim _ _
    rw [pull_comp,tri,← pull_comp,z,map_zero]
  · have eq : schemePullbackClassHom j (Stacks.Divisors.negativeTwistPicardClass E) =
        planeTwistClass k 1 :=
      DelPezzo.CubicPicard.pullbackClass_of_iso j (exceptionalIdealModule p.ker) T
        (Stacks.Divisors.isInvertible_negativeTwist_picard E) (planeTwistInv k 1) twist
    rw [Stacks.Divisors.negativeTwistPicardClass_eq_neg,map_neg] at eq
    exact (neg_neg _).symm.trans (congrArg Neg.neg eq)

set_option maxHeartbeats 600000 in
/-- Two Cartier cuts on the blowup, with respective section costs one
and three, suffice for the entire first infinitesimal neighbourhood. -/
theorem tangent_sections [IsIntegral Y] [IsNormal Y] [IsNoetherian Y]
    (s : Y ⟶ Spec (.of k)) [IsProper s] [Smooth s] [SmoothOfRelativeDimension 3 s]
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _) (nz : p.ker ≠ ⊥)
    (a : Y.picardGroup) :
    let f := blowUpToBase p.ker
    let B := schemePullbackClassHom f a
    let E := picardClass (exceptionalIdeal p.ker)
    sections s a ≤ sections (f ≫ s) (B - (2 : ℤ) • E) + 4 := by
  let f := blowUpToBase p.ker
  let B := schemePullbackClassHom f a
  let E := exceptionalIdeal p.ker
  let q := f ≫ s
  let z := picardClass E
  let r := schemePullbackClassHom E.subschemeι
  letI : IsIso f.c := isIso_c_blowUpToBase_of_isNormal p.ker nz
  letI : IsProper q := inferInstanceAs (IsProper (blowUpToBase p.ker ≫ s))
  obtain ⟨e,w,⟨twist⟩⟩ := exceptional_plane s p hp
  have tri : (e.hom ≫ E.subschemeι) ≫ f = projToSpecCoeff k 2 ≫ p :=
    (Category.assoc _ _ _).trans w
  obtain ⟨triv,neg⟩ := plane_classes p (e.hom ≫ E.subschemeι) tri twist a
  have face : e.hom ≫ E.subschemeι ≫ q = projToSpecCoeff k 2 := by
    change e.hom ≫ E.subschemeι ≫ f ≫ s = _
    rw [← Category.assoc,← Category.assoc,tri,Category.assoc,hp,Category.comp_id]
  have compare (c : (blowUp p.ker).picardGroup) :
      sections (E.subschemeι ≫ q) (r c) =
        sections (projToSpecCoeff k 2) (schemePullbackClassHom (e.hom ≫ E.subschemeι) c) := by
    refine (sections_iso (E.subschemeι ≫ q) e.hom (r c)).symm.trans ?_
    unfold r
    rw [face,pull_comp]
  have first := subtract_cartier q E B
  have second := subtract_cartier q E (B-z)
  have zero : schemePullbackClassHom (e.hom ≫ E.subschemeι) B = 0 := triv
  have minus : schemePullbackClassHom (e.hom ≫ E.subschemeι) z = -planeTwistClass k 1 := neg
  have cost := plane_sections k
  change sections q B ≤ sections q (B-z) + sections (E.subschemeι ≫ q) (r B) at first
  change sections q (B-z) ≤ sections q (B-z-z) + sections (E.subschemeι ≫ q) (r (B-z)) at second
  rw [compare,zero,cost.1] at first
  rw [compare,map_sub,zero,minus,zero_sub,neg_neg,cost.2] at second
  change sections s a ≤ sections q (B - (2 : ℤ) • z) + 4
  have eq : sections q B = sections s a := sections_modification s f a
  rw [two_zsmul,← sub_sub]
  omega

end FanoThreefolds.PanelE.GenusBound.Point
