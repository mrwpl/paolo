import FanoThreefolds.PanelEPointProjAtlasRestrictionDual
import FanoThreefolds.PanelEPointProjAtlasRestrictionCoordinates
import FanoThreefolds.PanelEPointProjAtlas
import StacksFrontier.AlgebraicGeometry.DeRham.DerivedDirectImage

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TensorProduct
open scoped TensorProduct
open Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.AlgebraicGeometry.AffineOpenDeRham
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveChart

namespace FanoThreefolds.PanelE.PointProjAtlas

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))

/-- Affine coordinates on the actual anticanonical sections of the original scheme.
A section acts on the canonical sheaf, and an algebraic three-form is evaluated
using its section on this very open. -/
def actualDualCoordinates (U : X.Opens) (hU : IsAffineOpen U) :
    Γ(sheafDual (canonicalBundle s),U) ≃ₗ[Γ(X,U)] Module.Dual Γ(X,U) (openThreeForms s U) := by
  letI : (canonicalBundle s).IsQuasicoherent := Scheme.Hom.isQuasicoherent_relativeDifferentialForms s 3
  exact (affineDualByEvaluation (canonicalBundle s) U hU).trans
    ((actualThreeForms s U hU).symm.arrowCongr (LinearEquiv.refl Γ(X,U) Γ(X,U)))

theorem actualDualCoordinates_apply (U : X.Opens) (hU : IsAffineOpen U)
    (t : Γ(sheafDual (canonicalBundle s),U)) (w : openThreeForms s U) :
    actualDualCoordinates s U hU t w =
      evalAt (canonicalBundle s) t (actualThreeForms s U hU w) := rfl

theorem actualDualCoordinates_restrict_d {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ U) (t : Γ(sheafDual (canonicalBundle s),U)) (a : Fin 3 → Γ(X,U)) :
    actualDualCoordinates s V hV ((sheafDual (canonicalBundle s)).presheaf.map (homOfLE h).op t)
      (exteriorPower.ιMulti Γ(X,V) 3 fun i =>
        CommRingCat.KaehlerDifferential.d (f := openCoeffHom s V) (X.presheaf.map (homOfLE h).op (a i))) =
      X.presheaf.map (homOfLE h).op (actualDualCoordinates s U hU t
        (exteriorPower.ιMulti Γ(X,U) 3 fun i => CommRingCat.KaehlerDifferential.d (f := openCoeffHom s U) (a i))) := by
  rw [actualDualCoordinates_apply,actualDualCoordinates_apply,← actualThreeForms_restrict_d s hU hV h a]
  exact evalAt_map (canonicalBundle s) h t _

private theorem openCoeff_res {U V : X.Opens} (h : V ≤ U) :
    openCoeffHom s U ≫ X.presheaf.map (homOfLE h).op = openCoeffHom s V := by
  let base := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  let r := X.presheaf.map (homOfLE h).op
  have tri : s.appLE ⊤ U le_top ≫ r = s.appLE ⊤ V le_top := s.appLE_map le_top (homOfLE h).op
  change (base ≫ s.appLE ⊤ U le_top) ≫ r = base ≫ s.appLE ⊤ V le_top
  exact (Category.assoc _ _ _).trans
    (congrArg (fun q : Γ(Spec (CommRingCat.of k),⊤) ⟶ Γ(X,V) => base ≫ q) tri)

/-- Localization of a dual three-form at a principal-open restriction, using the
given structure map in both rings. -/
def principalDualExtension {U V : X.Opens} (h : V ≤ U) (z : Γ(X,U))
    (hLoc : @IsLocalization.Away _ _ z Γ(X,V) _ (X.presheaf.map (homOfLE h).op).hom.toAlgebra)
    (l : Module.Dual Γ(X,U) (openThreeForms s U)) :
    Module.Dual Γ(X,V) (openThreeForms s V) := by
  letI := (openCoeffHom s U).hom.toAlgebra
  letI := (openCoeffHom s V).hom.toAlgebra
  letI := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  letI : IsScalarTower k Γ(X,U) Γ(X,V) :=
    isScalarTower_of_comp_eq _ _ _ (openCoeff_res s h)
  letI : IsLocalization.Away z Γ(X,V) := hLoc
  letI : Algebra.FormallyEtale Γ(X,U) Γ(X,V) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers z)
  exact extendFunctional (etaleThreeForms k Γ(X,U) Γ(X,V)) l

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2048 in
/-- The restriction in the sheaf on the original scheme, expressed on the actual
affine opens, is exactly extension of the anticanonical functional to the localized
coordinate ring, evaluated on every three-form there. -/
theorem actualDualCoordinates_restrict {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ U) (z : Γ(X,U))
    (hLoc : @IsLocalization.Away _ _ z Γ(X,V) _ (X.presheaf.map (homOfLE h).op).hom.toAlgebra)
    (t : Γ(sheafDual (canonicalBundle s),U)) :
    actualDualCoordinates s V hV ((sheafDual (canonicalBundle s)).presheaf.map (homOfLE h).op t) =
      principalDualExtension s h z hLoc (actualDualCoordinates s U hU t) := by
  let A := Γ(X,U)
  let B := Γ(X,V)
  letI : Algebra k A := (openCoeffHom s U).hom.toAlgebra
  letI : Algebra k B := (openCoeffHom s V).hom.toAlgebra
  letI : Algebra A B := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  letI : IsScalarTower k A B := isScalarTower_of_comp_eq _ _ _ (openCoeff_res s h)
  letI : IsLocalization.Away z B := hLoc
  letI : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers z)
  let e := etaleThreeForms k A B
  let t' := (sheafDual (canonicalBundle s)).presheaf.map (homOfLE h).op t
  let l : Module.Dual A ↥(⋀[A]^3 Ω[A⁄k]) := actualDualCoordinates s U hU t
  let p : Module.Dual B ↥(⋀[B]^3 Ω[B⁄k]) := actualDualCoordinates s V hV t'
  change p = extendFunctional e l
  apply functional_ext_of_one e
  intro w
  refine Eq.trans (b := algebraMap A B (l w)) ?_ (extendFunctional_one (R := A) (S := B) e l w).symm
  let f : ↥(⋀[A]^3 Ω[A⁄k]) →ₗ[A] B :=
    ((p.comp e.toLinearMap).restrictScalars A).comp (TensorProduct.mk A B ↥(⋀[A]^3 Ω[A⁄k]) 1)
  let g : ↥(⋀[A]^3 Ω[A⁄k]) →ₗ[A] B := (Algebra.linearMap A B).comp l
  have evalF (v : ↥(⋀[A]^3 Ω[A⁄k])) : f v = p (e (1 ⊗ₜ[A] v)) := by
    simp only [f, LinearMap.comp_apply, LinearMap.restrictScalars_apply, TensorProduct.mk_apply] <;> rfl
  have evalG (v : ↥(⋀[A]^3 Ω[A⁄k])) : g v = algebraMap A B (l v) := by
    simp only [g, LinearMap.comp_apply, Algebra.linearMap_apply]
  refine (evalF w).symm.trans (Eq.trans ?_ (evalG w))
  have zero_eq : f (0 : ↥(⋀[A]^3 Ω[A⁄k])) = g 0 := f.map_zero.trans g.map_zero.symm
  have add_eq (x y : ↥(⋀[A]^3 Ω[A⁄k])) (hx : f x = g x) (hy : f y = g y) :
      f (x + y) = g (x + y) :=
    (f.map_add x y).trans ((congrArg₂ (fun a b : B => a + b) hx hy).trans (g.map_add x y).symm)
  have smul_eq (c : A) (x : ↥(⋀[A]^3 Ω[A⁄k])) (hx : f x = g x) : f (c • x) = g (c • x) :=
    (f.map_smul c x).trans ((congrArg (fun b : B => c • b) hx).trans (g.map_smul c x).symm)
  refine eq_of_smul_ιMulti_d (openCoeffHom s U) 3 f g zero_eq add_eq smul_eq ?_ w
  intro a
  let v := exteriorPower.ιMulti A 3 (fun i => KaehlerDifferential.D k A (a i))
  refine (evalF v).trans (Eq.trans ?_ (evalG v).symm)
  exact (congrArg (fun v : ↥(⋀[B]^3 Ω[B⁄k]) => p v) (etaleThreeForms_one_d k A B a)).trans
    (actualDualCoordinates_restrict_d s hU hV h t a)

theorem projective_overlap_affine {n : ℕ} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    [IsClosedImmersion j] (a b : Fin (n+1)) :
    IsAffineOpen (subschemeChart j a ⊓ subschemeChart j b) := by
  rw [overlap_eq_basicOpen j a b]
  exact (isAffineOpen_subschemeChart j a).basicOpen _

/-- For the standard atlas on a polynomial projective closed subscheme, both legs
on every overlap are the actual localized dual-three-form maps over the original
field. This applies in particular to the quotient by a finite homogeneous ideal. -/
theorem projective_dual_restriction_squares {n : ℕ}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion j] (a b : Fin (n+1)) :
    let p := j ≫ projToSpecCoeff k n
    let U := subschemeChart j a
    let V := subschemeChart j b
    let W := U ⊓ V
    let A := sheafDual (canonicalBundle p)
    (∀ t : Γ(A,U), actualDualCoordinates p W (projective_overlap_affine j a b)
      (A.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op t) =
        principalDualExtension p inf_le_left (coordRatio j a b) (overlap_localizations j a b).1
          (actualDualCoordinates p U (isAffineOpen_subschemeChart j a) t)) ∧
    (∀ t : Γ(A,V), actualDualCoordinates p W (projective_overlap_affine j a b)
      (A.presheaf.map (homOfLE (inf_le_right : W ≤ V)).op t) =
        principalDualExtension p inf_le_right (coordRatio j b a) (overlap_localizations j a b).2
          (actualDualCoordinates p V (isAffineOpen_subschemeChart j b) t)) := by
  intro p U V W A
  exact ⟨actualDualCoordinates_restrict p (isAffineOpen_subschemeChart j a)
      (projective_overlap_affine j a b) inf_le_left (coordRatio j a b) (overlap_localizations j a b).1,
    actualDualCoordinates_restrict p (isAffineOpen_subschemeChart j b)
      (projective_overlap_affine j a b) inf_le_right (coordRatio j b a) (overlap_localizations j a b).2⟩

end FanoThreefolds.PanelE.PointProjAtlas
