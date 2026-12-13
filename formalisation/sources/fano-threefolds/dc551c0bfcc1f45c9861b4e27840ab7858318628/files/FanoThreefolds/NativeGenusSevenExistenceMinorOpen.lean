import FanoThreefolds.NativeGenusSevenExistenceCharts
import FanoThreefolds.ClaudeGenusEightExistenceUnit09

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart TopologicalSpace
open FanoThreefolds.PanelE.Claude20261209.GenusEight.RChart (jacobian std_of_jacobian smoothRel_of_appLE)
universe u
namespace FanoThreefolds.PanelE.GenusSeven.Existence
noncomputable section

variable (k : Type u) [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

def minorOpen (m : Fin 16) (e : Fin 7 ↪ Flag.Vars.{u}) :
    (familyIdeal k).subscheme.Opens :=
  (familyIdeal k).subscheme.basicOpen (relativeChart k m (jacobian (relativeRow k m) e))

theorem smooth_minorOpen (m : Fin 16) (e : Fin 7 ↪ Flag.Vars.{u}) :
    SmoothOfRelativeDimension 3 ((minorOpen k m e).ι ≫ project k) := by
  let X := (familyIdeal k).subscheme
  let V := subschemeChart (familyIdeal k).subschemeι m
  have hV : IsAffineOpen V := isAffineOpen_subschemeChart _ _
  let s : Γ(X,V) := relativeChart k m (jacobian (relativeRow k m) e)
  let T := Γ(X,X.basicOpen s)
  haveI : IsLocalization.Away s T := hV.isLocalization_basicOpen s
  let chartToQuotient : Γ(X,V) ≃+* relativeRing k m := (relativeChart k m).symm
  have ext := IsLocalization.isLocalization_of_base_ringEquiv
    (R := Γ(X,V)) (P := relativeRing k m) (Submonoid.powers s) T chartToQuotient
  letI : Algebra (relativeRing k m) T :=
    ((algebraMap Γ(X,V) T).comp chartToQuotient.symm.toRingHom).toAlgebra
  haveI : IsLocalization.Away (jacobian (relativeRow k m) e) T := by
    have pow : (Submonoid.powers s).map chartToQuotient =
        Submonoid.powers (jacobian (relativeRow k m) e) :=
      (Submonoid.map_powers _ _).trans (congrArg Submonoid.powers
        ((relativeChart k m).symm_apply_apply _))
    rw [pow] at ext
    exact ext
  have card : Nat.card Flag.Vars.{u} = 10 :=
    (Nat.card_congr Equiv.ulift).trans (Nat.card_fin 10)
  have std := std_of_jacobian (relativeRow k m) e T
  rw [card] at std
  let ε : Coeff k ≃+* Γ(Space k, ⊤) :=
    (Scheme.ΓSpecIso (.of (Coeff k))).symm.commRingCatIsoToRingEquiv
  have factor : (project k).appLE ⊤ V le_top ≫ X.presheaf.map (homOfLE (X.basicOpen_le s)).op =
      (project k).appLE ⊤ (X.basicOpen s) le_top := Scheme.Hom.appLE_map _ _ _
  have quotientSmooth := RingHom.locally_of (R := Coeff k) (S := T)
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 3)) _ std
  have localSmooth : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 3)
      (((project k).appLE ⊤ (X.basicOpen s) le_top).hom.comp ε.toRingHom) := by
    dsimp only [ε]
    rw [← factor, CommRingCat.hom_comp, RingHom.comp_assoc, chart_structure_map k m,
      ← RingHom.comp_assoc]
    exact quotientSmooth
  have iso := RingHom.locally_respectsIso (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 3))
  have back := iso.2 _ ε.symm localSmooth
  rw [RingHom.comp_assoc, show ε.toRingHom.comp ε.symm.toRingHom = RingHom.id _ from
    RingHom.ext ε.apply_symm_apply, RingHom.comp_id] at back
  exact smoothRel_of_appLE (project k) (X.basicOpen s) (hV.basicOpen s) 3 back

end
end FanoThreefolds.PanelE.GenusSeven.Existence
