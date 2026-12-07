import FanoThreefolds.PanelEPointProjAtlasForms
import FanoThreefolds.CubicProposal
import StacksFrontier.AlgebraicGeometry.DeRham.Complex.AffineOpenDeRhamRestriction

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TensorProduct
open Stacks.AlgebraicGeometry.AffineOpenDeRham
open scoped TensorProduct

namespace FanoThreefolds.PanelE.PointProjAtlas

universe u

/-- Changing the coefficient ring by an isomorphism leaves relative differentials
unchanged. Keeping the quotient ring itself fixed preserves its named elements. -/
def baseIsoOneForms {k R A : CommRingCat.{u}} (e : k ≅ R) (φ : R ⟶ A) :
    ↥(CommRingCat.KaehlerDifferential (e.hom ≫ φ)) ≃ₗ[A] ↥(CommRingCat.KaehlerDifferential φ) := by
  letI : Algebra k R := e.hom.hom.toAlgebra
  letI : Algebra R A := φ.hom.toAlgebra
  letI : Algebra k A := (e.hom ≫ φ).hom.toAlgebra
  letI : IsScalarTower k R A := isScalarTower_of_comp_eq e.hom (e.hom ≫ φ) φ rfl
  letI : Subsingleton Ω[R⁄k] := KaehlerDifferential.subsingleton_of_surjective k R
    (ConcreteCategory.bijective_of_isIso e.hom).surjective
  refine LinearEquiv.ofBijective (KaehlerDifferential.map k R A A)
    ⟨?_,KaehlerDifferential.map_surjective k R A⟩
  rw [← LinearMap.ker_eq_bot, ← KaehlerDifferential.range_mapBaseChange]
  have zero : KaehlerDifferential.mapBaseChange k R A = 0 := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul a v => simp [Subsingleton.elim v (0 : Ω[R⁄k])]
  simp [zero]

theorem baseIsoOneForms_d {k R A : CommRingCat.{u}} (e : k ≅ R) (φ : R ⟶ A) (a : A) :
    baseIsoOneForms e φ (CommRingCat.KaehlerDifferential.d (f := e.hom ≫ φ) a) =
      CommRingCat.KaehlerDifferential.d (f := φ) a := by
  letI : Algebra k R := e.hom.hom.toAlgebra
  letI : Algebra R A := φ.hom.toAlgebra
  letI : Algebra k A := (e.hom ≫ φ).hom.toAlgebra
  letI : IsScalarTower k R A := isScalarTower_of_comp_eq e.hom (e.hom ≫ φ) φ rfl
  exact KaehlerDifferential.map_D k R A A a

def baseIsoThreeForms {k R A : CommRingCat.{u}} (e : k ≅ R) (φ : R ⟶ A) :
    ↥(⋀[A]^3 ↥(CommRingCat.KaehlerDifferential (e.hom ≫ φ))) ≃ₗ[A]
      ↥(⋀[A]^3 ↥(CommRingCat.KaehlerDifferential φ)) :=
  exteriorPowerCongr 3 (baseIsoOneForms e φ)

theorem baseIsoThreeForms_d {k R A : CommRingCat.{u}} (e : k ≅ R) (φ : R ⟶ A) (a : Fin 3 → A) :
    baseIsoThreeForms e φ
      (exteriorPower.ιMulti A 3 fun i => CommRingCat.KaehlerDifferential.d (f := e.hom ≫ φ) (a i)) =
      exteriorPower.ιMulti A 3 fun i => CommRingCat.KaehlerDifferential.d (f := φ) (a i) := by
  change exteriorPower.map 3 (baseIsoOneForms e φ).toLinearMap _ = _
  rw [exteriorPower.map_apply_ιMulti]
  exact congrArg (exteriorPower.ιMulti A 3) (funext fun i => baseIsoOneForms_d e φ (a i))

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))

/-- The given field acts on functions on each open by its actual structure map. -/
abbrev openCoeffHom (U : X.Opens) : CommRingCat.of k ⟶ Γ(X,U) :=
  (Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ U le_top

abbrev openThreeForms (U : X.Opens) := ↥(⋀[Γ(X,U)]^3 ↥(CommRingCat.KaehlerDifferential (openCoeffHom s U)))

/-- The algebraic three-forms over the original field and the actual sections of
the original canonical sheaf over this affine open. -/
def actualThreeForms (U : X.Opens) (hU : IsAffineOpen U) :
    openThreeForms s U ≃ₗ[Γ(X,U)] Γ(canonicalBundle s,U) :=
  (baseIsoThreeForms (Scheme.ΓSpecIso (.of k)).symm (s.appLE ⊤ U le_top)).trans
    (formsSectionsIso s hU (isAffineOpen_top _) le_top 3).symm.toLinearEquiv

set_option maxRecDepth 2048 in
private theorem actualThreeForms_on_wedge {U : X.Opens} (hU : IsAffineOpen U)
    (a : Fin 3 → Γ(X,U)) :
    actualThreeForms s U hU (exteriorPower.ιMulti Γ(X,U) 3 fun i =>
      CommRingCat.KaehlerDifferential.d (f := openCoeffHom s U) (a i)) =
    (formsSectionsIso s hU (isAffineOpen_top _) le_top 3).inv
      (exteriorPower.ιMulti Γ(X,U) 3 fun i =>
        CommRingCat.KaehlerDifferential.d (f := s.appLE ⊤ U le_top) (a i)) := by
  let b := s.appLE ⊤ U le_top
  let θ := baseIsoThreeForms (Scheme.ΓSpecIso (.of k)).symm b
  let E := formsSectionsIso s hU (isAffineOpen_top _) le_top 3
  let x : openThreeForms s U := exteriorPower.ιMulti Γ(X,U) 3 fun i =>
    CommRingCat.KaehlerDifferential.d (f := openCoeffHom s U) (a i)
  let y := exteriorPower.ιMulti Γ(X,U) 3 fun i =>
    CommRingCat.KaehlerDifferential.d (f := b) (a i)
  have hxy : θ x = y := baseIsoThreeForms_d (Scheme.ΓSpecIso (.of k)).symm b a
  change (θ.trans E.symm.toLinearEquiv) x = E.inv y
  calc
    _ = E.symm.toLinearEquiv (θ x) := LinearEquiv.trans_apply (e₁₂ := θ) (e₂₃ := E.symm.toLinearEquiv) x
    _ = E.symm.toLinearEquiv y := congrArg (fun z : ↥(⋀[Γ(X,U)]^3 ↥(CommRingCat.KaehlerDifferential b)) =>
      E.symm.toLinearEquiv z) hxy
    _ = E.inv y := CategoryTheory.Iso.toLinearEquiv_apply E.symm y

set_option maxRecDepth 2048 in
/-- Restricting the section represented by a wedge of three differentials really
sends each differential to that of the restricted function on the smaller open. -/
theorem actualThreeForms_restrict_d {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ U) (a : Fin 3 → Γ(X,U)) :
    (canonicalBundle s).presheaf.map (homOfLE h).op
      (actualThreeForms s U hU (exteriorPower.ιMulti Γ(X,U) 3
        fun i => CommRingCat.KaehlerDifferential.d (f := openCoeffHom s U) (a i))) =
      actualThreeForms s V hV (exteriorPower.ιMulti Γ(X,V) 3 fun i =>
        CommRingCat.KaehlerDifferential.d (f := openCoeffHom s V) (X.presheaf.map (homOfLE h).op (a i))) := by
  let b := s.appLE ⊤ U le_top
  let c := s.appLE ⊤ V le_top
  let g := X.presheaf.map (homOfLE h).op
  let w := exteriorPower.ιMulti Γ(X,U) 3 fun i =>
    CommRingCat.KaehlerDifferential.d (f := b) (a i)
  have tri : b ≫ g = c := s.appLE_map le_top (homOfLE h).op
  have hr := formsSectionsIso_inv_restrict (f := s) hU hV (isAffineOpen_top _)
    le_top le_top h 3 w
  have hv := congrArg (fun z => (formsSectionsIso s hV (isAffineOpen_top _) le_top 3).inv z)
    (formsMap_ιMulti_d b c g tri 3 a)
  exact (congrArg (fun z : Γ(canonicalBundle s,U) => (canonicalBundle s).presheaf.map (homOfLE h).op z)
    (actualThreeForms_on_wedge s hU a)).trans
    (hr.trans (hv.trans (actualThreeForms_on_wedge s hV (fun i => g (a i))).symm))

end FanoThreefolds.PanelE.PointProjAtlas
