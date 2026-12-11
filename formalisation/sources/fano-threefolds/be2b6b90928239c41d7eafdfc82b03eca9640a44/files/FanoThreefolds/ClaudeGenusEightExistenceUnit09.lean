import FanoThreefolds.ClaudeGenusEightExistenceUnit06
import FanoThreefolds.ClaudeGenusEightExistenceUnit08
import FanoThreefolds.APIGenusEightConstructionUnit18

/-! Standard smoothness of relative dimension three of the universal family over the basic
open of a Jacobian minor in a pivot chart. -/

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame (Vars)
universe u
namespace FanoThreefolds.PanelE.Claude20261209.GenusEight.RChart
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

section algebra
variable {A σ : Type u} [CommRing A] {m : ℕ}

abbrev QRing (f : Fin m → MvPolynomial σ A) := MvPolynomial σ A ⧸ Ideal.span (Set.range f)

private abbrev pres (f : Fin m → MvPolynomial σ A) :
    Algebra.Presentation A (QRing f) σ (Fin m) := Algebra.Presentation.naive (v := f)

/-- The Jacobian minor of the relations in the chosen variables, in the quotient ring. -/
abbrev jacobian (f : Fin m → MvPolynomial σ A) (e : Fin m ↪ σ) : QRing f :=
  Ideal.Quotient.mk (Ideal.span (Set.range f)) ((Matrix.of fun a b : Fin m => pderiv (e a) (f b)).det)

private theorem jac_eq (f : Fin m → MvPolynomial σ A) (e : Fin m ↪ σ) :
    (Algebra.PreSubmersivePresentation.mk (pres f) e e.injective).jacobian = jacobian f e := by
  classical
  let I := Ideal.span (Set.range f)
  let P := pres f
  have quotient (g : MvPolynomial σ A) : algebraMap P.Ring (QRing f) g = Ideal.Quotient.mk I g := by
    rw [Algebra.Generators.algebraMap_apply]
    have ev : (aeval P.val : MvPolynomial σ A →ₐ[A] QRing f) = Ideal.Quotient.mkₐ A I := by
      apply algHom_ext; intro j; simp [P,Algebra.Presentation.naive,Algebra.Generators.naive_val] <;> rfl
    exact DFunLike.congr_fun ev g
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,quotient]
  apply congrArg (Ideal.Quotient.mk I); apply congrArg Matrix.det; ext a b
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]; rfl

theorem std_loc [Finite σ] (f : Fin m → MvPolynomial σ A) (e : Fin m ↪ σ) :
    RingHom.IsStandardSmoothOfRelativeDimension (Nat.card σ - m)
      (algebraMap A (Localization.Away (jacobian f e))) := by
  classical
  letI := Fintype.ofFinite σ
  let E := Algebra.PreSubmersivePresentation.mk (pres f) e e.injective
  have hz : E.jacobian = jacobian f e := jac_eq f e
  rw [← hz]
  let z := E.jacobian
  let T := Localization.Away z
  have unit : IsUnit (algebraMap (QRing f) T z) :=
    IsLocalization.map_units T (⟨z, Submonoid.mem_powers z⟩ : Submonoid.powers z)
  let L := Algebra.PreSubmersivePresentation.localizationAway T z
  have hj : IsUnit (L.comp E).jacobian := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
    exact unit.mul unit
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact (Algebra.SubmersivePresentation.mk _ hj).isStandardSmoothOfRelativeDimension
    (by simp [Algebra.Presentation.dimension,Nat.card_sum] <;> omega)

/-- Localizing the naive presentation at a Jacobian minor is standard smooth, for any
model of the localization. -/
theorem std_of_jacobian [Finite σ] (f : Fin m → MvPolynomial σ A) (e : Fin m ↪ σ)
    (T : Type u) [CommRing T] [Algebra (QRing f) T] [IsLocalization.Away (jacobian f e) T] :
    RingHom.IsStandardSmoothOfRelativeDimension (Nat.card σ - m)
      ((algebraMap (QRing f) T).comp (algebraMap A (QRing f))) := by
  let φ := IsLocalization.algEquiv (Submonoid.powers (jacobian f e))
    (Localization.Away (jacobian f e)) T
  have eq : (algebraMap (QRing f) T).comp (algebraMap A (QRing f)) =
      φ.toRingEquiv.toRingHom.comp (algebraMap A (Localization.Away (jacobian f e))) := by
    rw [IsScalarTower.algebraMap_eq A (QRing f) (Localization.Away (jacobian f e))]
    refine RingHom.ext fun a => ?_
    change algebraMap (QRing f) T _ = φ (algebraMap (QRing f) _ _)
    exact (φ.commutes _).symm
  rw [eq]
  exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.1 _ φ.toRingEquiv (std_loc f e)

end algebra

/-- Smoothness of a restriction to an affine open from its value on sections. -/
theorem smoothRel_of_appLE {X Y : Scheme.{u}} [IsAffine Y] (f : X ⟶ Y) (W : X.Opens)
    (hW : IsAffineOpen W) (n : ℕ)
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) (f.appLE ⊤ W le_top).hom) :
    SmoothOfRelativeDimension n (W.ι ≫ f) := by
  haveI : IsAffine W.toScheme := hW
  rw [HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension n)]
  have e : (W.ι ≫ f).appTop = f.appLE ⊤ (W.ι ''ᵁ ⊤) le_top := by
    rw [Scheme.Hom.comp_appTop, Scheme.Opens.ι_appTop]; rfl
  rw [e]
  exact (f.appLE_congr _ rfl (Scheme.Opens.ι_image_top W).symm
    (fun g => RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) g.hom)).mp h

section field
variable (k : Type u) [Field k] (t : Fin 15)

/-- The five substituted universal equations on the `t`-th chart. -/
abbrev eqs : Fin 5 → MvPolynomial (Vars.{u} t) (Coeff k) :=
  fun i => minorSubst (Coeff k) t (dehomCoeff (Coeff k) t (Ring.uLin k i).val)

theorem vars_card : Nat.card (Vars.{u} t) = 8 :=
  (Nat.card_congr ((Grassmannian.chartIndexEquiv (k := 4) (n := 6)
    (API20261208.GenusEight.Frame.plus t)).trans Equiv.ulift)).trans (Nat.card_fin 8)

/-- The basic open of a Jacobian minor of the chart presentation. -/
def jacOpen (e : Fin 5 ↪ Vars.{u} t) : (Ring.univ k).subscheme.Opens :=
  (Ring.univ k).subscheme.basicOpen (chartEquiv k t (jacobian (eqs k t) e))

theorem jacOpen_le (e : Fin 5 ↪ Vars.{u} t) : jacOpen k t e ≤ subschemeChart (univι k) t :=
  Scheme.basicOpen_le _ _

theorem smooth_jacOpen (e : Fin 5 ↪ Vars.{u} t) :
    SmoothOfRelativeDimension 3 ((jacOpen k t e).ι ≫ Ring.project k) := by
  let X := (Ring.univ k).subscheme
  let V := subschemeChart (univι k) t
  have hV : IsAffineOpen V := isAffineOpen_subschemeChart (univι k) t
  let s : Γ(X, V) := chartEquiv k t (jacobian (eqs k t) e)
  let T := Γ(X, X.basicOpen s)
  haveI : IsLocalization.Away s T := hV.isLocalization_basicOpen s
  have h0 := IsLocalization.isLocalization_of_base_ringEquiv (Submonoid.powers s) T
    (chartEquiv k t).symm
  letI : Algebra (ChartRing k t) T :=
    ((algebraMap Γ(X, V) T).comp (chartEquiv k t).symm.symm.toRingHom).toAlgebra
  haveI : IsLocalization.Away (jacobian (eqs k t) e) T := by
    have hm : (Submonoid.powers s).map (chartEquiv k t).symm =
        Submonoid.powers (jacobian (eqs k t) e) := by
      rw [Submonoid.map_powers]
      exact congrArg Submonoid.powers ((chartEquiv k t).symm_apply_apply _)
    rw [hm] at h0
    exact h0
  have std := std_of_jacobian (eqs k t) e T
  rw [vars_card] at std
  let ε := (Scheme.ΓSpecIso (.of (Coeff k))).symm.commRingCatIsoToRingEquiv
  have hmap : (Ring.project k).appLE ⊤ V le_top ≫ X.presheaf.map (homOfLE (X.basicOpen_le s)).op =
      (Ring.project k).appLE ⊤ (X.basicOpen s) le_top :=
    Scheme.Hom.appLE_map _ _ _
  have eq : ((Ring.project k).appLE ⊤ (X.basicOpen s) le_top).hom.comp ε.toRingHom =
      (algebraMap (ChartRing k t) T).comp (algebraMap (Coeff k) (ChartRing k t)) := by
    rw [← hmap, CommRingCat.hom_comp, RingHom.comp_assoc, chart_structure_map]
    rfl
  have loc : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 3)
      (((Ring.project k).appLE ⊤ (X.basicOpen s) le_top).hom.comp ε.toRingHom) := by
    rw [eq]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ std
  have iso := RingHom.locally_respectsIso
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 3))
  have back := iso.2 _ ε.symm loc
  rw [RingHom.comp_assoc, show ε.toRingHom.comp ε.symm.toRingHom = RingHom.id _ from
    RingHom.ext ε.apply_symm_apply, RingHom.comp_id] at back
  exact smoothRel_of_appLE (Ring.project k) (X.basicOpen s) (hV.basicOpen s) 3 back

end field

end
end FanoThreefolds.PanelE.Claude20261209.GenusEight.RChart
