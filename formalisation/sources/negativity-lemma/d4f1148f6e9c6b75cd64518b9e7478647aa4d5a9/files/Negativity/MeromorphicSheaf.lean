import Negativity.CurveNormalization
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule

/-!
The sheaf of rational functions on an integral scheme as the pushforward of
the structure sheaf from its generic point. This provides an actual ambient
sheaf of modules in which the fractional ideal sheaf `O(D)` can be built as
a subsheaf. It uses no pointwise oracle for sections or degrees.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace

namespace Negativity

universe u

/-- The sheaf of meromorphic functions on an integral scheme, viewed as a
module over its structure sheaf. -/
def meromorphicSheaf (Y : Scheme.{u}) [IsIntegral Y] : Y.Modules :=
  (Scheme.Modules.pushforward (genericToScheme Y)).obj
    (SheafOfModules.unit (Spec Y.functionField).ringCatSheaf)

/-- The generic-point morphism sends the unique point of its source to the
generic point of `Y`. -/
theorem genericToScheme_apply (Y : Scheme.{u}) [IsIntegral Y]
    (q : Spec Y.functionField) :
    (genericToScheme Y).base q = genericPoint Y := by
  letI : Unique (Spec Y.functionField) :=
    inferInstanceAs (Unique (Spec (.of (Y.functionField : Type u))))
  change (Y.fromSpecStalk (genericPoint Y)).base q = genericPoint Y
  have hq : q = closedPoint (Y.presheaf.stalk (genericPoint Y)) :=
    Subsingleton.elim _ _
  rw [hq]
  exact Y.fromSpecStalk_closedPoint

/-- Any nonempty open contains the generic point, so its inverse image in
the generic-point scheme is the entire one-point space. -/
theorem genericToScheme_preimage_eq_top (Y : Scheme.{u}) [IsIntegral Y]
    (U : Y.Opens) [Nonempty U] :
    (genericToScheme Y) ⁻¹ᵁ U = ⊤ := by
  apply le_antisymm le_top
  intro q _
  change (genericToScheme Y).base q ∈ U
  rw [genericToScheme_apply]
  exact ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr
    (by simpa using (inferInstance : Nonempty U))

/-- The sections of the meromorphic sheaf over `U` are the structure-sheaf
sections of the generic-point scheme over its preimage of `U`. -/
theorem meromorphicSheaf_sections (Y : Scheme.{u}) [IsIntegral Y]
    (U : Y.Opens) :
    Γ(meromorphicSheaf Y, U) =
      Γ(SheafOfModules.unit (Spec Y.functionField).ringCatSheaf,
        (genericToScheme Y) ⁻¹ᵁ U) :=
  Scheme.Modules.pushforward_obj_obj (genericToScheme Y) _ U

/-- A section of the meromorphic sheaf on a nonempty open is a rational
function in the scheme's function field. -/
def meromorphicSectionValue (Y : Scheme.{u}) [IsIntegral Y]
    (U : Y.Opens) [Nonempty U]
    (s : Γ(meromorphicSheaf Y, U)) : Y.functionField := by
  let s0 : Γ(SheafOfModules.unit (Spec Y.functionField).ringCatSheaf,
      (genericToScheme Y) ⁻¹ᵁ U) := by
    exact s
  let s1 : Γ(Spec Y.functionField, (genericToScheme Y) ⁻¹ᵁ U) := s0
  exact (Scheme.ΓSpecIso Y.functionField).hom
    ((Spec Y.functionField).presheaf.map
      (eqToHom (genericToScheme_preimage_eq_top Y U).symm).op s1)

/-- A function-field element gives a meromorphic section on any nonempty
open. This is the inverse direction to generic evaluation. -/
def meromorphicSectionOfValue (Y : Scheme.{u}) [IsIntegral Y]
    (U : Y.Opens) [Nonempty U] (r : Y.functionField) :
    Γ(meromorphicSheaf Y, U) := by
  let t : Γ(Spec Y.functionField, ⊤) :=
    (Scheme.ΓSpecIso Y.functionField).inv r
  let t' : Γ(Spec Y.functionField, (genericToScheme Y) ⁻¹ᵁ U) :=
    (Spec Y.functionField).presheaf.map
      (eqToHom (genericToScheme_preimage_eq_top Y U)).op t
  exact t'

@[simp]
theorem meromorphicSectionValue_ofValue (Y : Scheme.{u}) [IsIntegral Y]
    (U : Y.Opens) [Nonempty U] (r : Y.functionField) :
    meromorphicSectionValue Y U (meromorphicSectionOfValue Y U r) = r := by
  simp [meromorphicSectionValue, meromorphicSectionOfValue]

/-- Generic evaluation is onto: every rational function is a meromorphic
section on a nonempty open. -/
theorem meromorphicSectionValue_surjective (Y : Scheme.{u}) [IsIntegral Y]
    (U : Y.Opens) [Nonempty U] :
    Function.Surjective (meromorphicSectionValue Y U) := by
  intro r
  refine ⟨meromorphicSectionOfValue Y U r, ?_⟩
  exact meromorphicSectionValue_ofValue Y U r

/-- A meromorphic section is determined by its value in the function field. -/
theorem meromorphicSectionValue_injective (Y : Scheme.{u}) [IsIntegral Y]
    (U : Y.Opens) [Nonempty U] :
    Function.Injective (meromorphicSectionValue Y U) := by
  intro s t h
  have hc :
      (Spec Y.functionField).presheaf.map
          (eqToHom (genericToScheme_preimage_eq_top Y U).symm).op ≫
        (Spec Y.functionField).presheaf.map
          (eqToHom (genericToScheme_preimage_eq_top Y U)).op = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp]
    simp
  have hs : meromorphicSectionOfValue Y U (meromorphicSectionValue Y U s) = s := by
    simp only [meromorphicSectionOfValue, meromorphicSectionValue,
      Iso.hom_inv_id_apply]
    let s0 : Γ(Spec Y.functionField, (genericToScheme Y) ⁻¹ᵁ U) := s
    change ((Spec Y.functionField).presheaf.map
          (eqToHom (genericToScheme_preimage_eq_top Y U)).op).hom
        (((Spec Y.functionField).presheaf.map
          (eqToHom (genericToScheme_preimage_eq_top Y U).symm).op).hom s0) = s0
    rw [← CommRingCat.comp_apply, hc]
    rfl
  have ht : meromorphicSectionOfValue Y U (meromorphicSectionValue Y U t) = t := by
    simpa only using (show meromorphicSectionOfValue Y U
      (meromorphicSectionValue Y U t) = t from by
        simp only [meromorphicSectionOfValue, meromorphicSectionValue,
          Iso.hom_inv_id_apply]
        let t0 : Γ(Spec Y.functionField, (genericToScheme Y) ⁻¹ᵁ U) := t
        change ((Spec Y.functionField).presheaf.map
          (eqToHom (genericToScheme_preimage_eq_top Y U)).op).hom
          (((Spec Y.functionField).presheaf.map
            (eqToHom (genericToScheme_preimage_eq_top Y U).symm).op).hom t0) = t0
        rw [← CommRingCat.comp_apply, hc]
        rfl)
  calc
    s = meromorphicSectionOfValue Y U (meromorphicSectionValue Y U s) := hs.symm
    _ = meromorphicSectionOfValue Y U (meromorphicSectionValue Y U t) := by rw [h]
    _ = t := ht

/-- The canonical identification of meromorphic sections on a nonempty open
with the function field. -/
def meromorphicSectionsEquiv (Y : Scheme.{u}) [IsIntegral Y]
    (U : Y.Opens) [Nonempty U] :
    Γ(meromorphicSheaf Y, U) ≃ Y.functionField :=
  Equiv.ofBijective (meromorphicSectionValue Y U)
    ⟨meromorphicSectionValue_injective Y U,
      meromorphicSectionValue_surjective Y U⟩

/-- Generic evaluation is additive on meromorphic sections. -/
theorem meromorphicSectionValue_add (Y : Scheme.{u}) [IsIntegral Y]
    (U : Y.Opens) [Nonempty U]
    (s t : Γ(meromorphicSheaf Y, U)) :
    meromorphicSectionValue Y U (s + t) =
      meromorphicSectionValue Y U s + meromorphicSectionValue Y U t := by
  let s0 : Γ(Spec Y.functionField, (genericToScheme Y) ⁻¹ᵁ U) := s
  let t0 : Γ(Spec Y.functionField, (genericToScheme Y) ⁻¹ᵁ U) := t
  change (Scheme.ΓSpecIso Y.functionField).hom.hom
      (((Spec Y.functionField).presheaf.map
        (eqToHom (genericToScheme_preimage_eq_top Y U).symm).op).hom (s0 + t0)) =
    (Scheme.ΓSpecIso Y.functionField).hom.hom
      (((Spec Y.functionField).presheaf.map
        (eqToHom (genericToScheme_preimage_eq_top Y U).symm).op).hom s0) +
    (Scheme.ΓSpecIso Y.functionField).hom.hom
      (((Spec Y.functionField).presheaf.map
        (eqToHom (genericToScheme_preimage_eq_top Y U).symm).op).hom t0)
  simp

theorem meromorphicSectionValue_zero (Y : Scheme.{u}) [IsIntegral Y]
    (U : Y.Opens) [Nonempty U] :
    meromorphicSectionValue Y U 0 = 0 := by
  change (Scheme.ΓSpecIso Y.functionField).hom.hom
      (((Spec Y.functionField).presheaf.map
        (eqToHom (genericToScheme_preimage_eq_top Y U).symm).op).hom
          (0 : Γ(Spec Y.functionField, (genericToScheme Y) ⁻¹ᵁ U))) = 0
  simp

/-- The additive identification used to transport fractional-ideal
conditions from the function field to the ambient meromorphic sheaf. -/
def meromorphicSectionsAddEquiv (Y : Scheme.{u}) [IsIntegral Y]
    (U : Y.Opens) [Nonempty U] :
    Γ(meromorphicSheaf Y, U) ≃+ Y.functionField := by
  let e : Γ(meromorphicSheaf Y, U) →+ Y.functionField :=
    { toFun := meromorphicSectionValue Y U
      map_zero' := meromorphicSectionValue_zero Y U
      map_add' := meromorphicSectionValue_add Y U }
  exact AddEquiv.ofBijective e
    ⟨meromorphicSectionValue_injective Y U,
      meromorphicSectionValue_surjective Y U⟩

/-- The map from a regular section to the generic-point scheme agrees with
the ordinary germ in the function field. -/
theorem genericApp_value (Y : Scheme.{u}) [IsIntegral Y]
    (U : Y.Opens) [Nonempty U] (a : Γ(Y, U)) :
    (Scheme.ΓSpecIso Y.functionField).hom
      ((Spec Y.functionField).presheaf.map
        (eqToHom (genericToScheme_preimage_eq_top Y U).symm).op
          ((genericToScheme Y).app U a)) = Y.germToFunctionField U a := by
  let hη : genericPoint Y ∈ U :=
    ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr
      (by simpa using (inferInstance : Nonempty U))
  let hfull : (Y.fromSpecStalk (genericPoint Y) ⁻¹ᵁ U) = ⊤ :=
    genericToScheme_preimage_eq_top Y U
  change (Scheme.ΓSpecIso Y.functionField).hom
      ((Spec Y.functionField).presheaf.map (eqToHom hfull.symm).op
        ((Y.fromSpecStalk (genericPoint Y)).app U a)) = Y.germToFunctionField U a
  rw [Scheme.fromSpecStalk_app hη]
  have hcomp :
      (Spec Y.functionField).presheaf.map
          (homOfLE (le_top :
            (Y.fromSpecStalk (genericPoint Y) ⁻¹ᵁ U) ≤ ⊤)).op ≫
        (Spec Y.functionField).presheaf.map (eqToHom hfull.symm).op = 𝟙 _ := by
    rw [← Functor.map_comp]
    have he : (homOfLE (le_top :
        (Y.fromSpecStalk (genericPoint Y) ⁻¹ᵁ U) ≤ ⊤)).op ≫
        (eqToHom hfull.symm).op = 𝟙 _ := Subsingleton.elim _ _
    rw [he]
    exact (Spec Y.functionField).presheaf.map_id _
  have hcomp' :
      (Spec Y.functionField).presheaf.map
          (homOfLE (le_top :
            (Y.fromSpecStalk (genericPoint Y) ⁻¹ᵁ U) ≤ ⊤)).op ≫
        ((Spec Y.functionField).presheaf.map (eqToHom hfull.symm).op ≫
          (Scheme.ΓSpecIso Y.functionField).hom) =
            (Scheme.ΓSpecIso Y.functionField).hom := by
    rw [← Category.assoc, hcomp, Category.id_comp]
  simp only [← ConcreteCategory.comp_apply, Category.assoc]
  rw [hcomp']
  simp [Scheme.germToFunctionField]

/-- Scalar multiplication of meromorphic sections is multiplication of
their generic values by the regular function's generic value. -/
theorem meromorphicSectionValue_smul (Y : Scheme.{u}) [IsIntegral Y]
    (U : Y.Opens) [Nonempty U]
    (a : Γ(Y, U)) (s : Γ(meromorphicSheaf Y, U)) :
    meromorphicSectionValue Y U (a • s) =
      Y.germToFunctionField U a * meromorphicSectionValue Y U s := by
  let s0 : Γ(Spec Y.functionField, (genericToScheme Y) ⁻¹ᵁ U) := s
  let a0 : Γ(Spec Y.functionField, (genericToScheme Y) ⁻¹ᵁ U) :=
    (genericToScheme Y).app U a
  change (Scheme.ΓSpecIso Y.functionField).hom.hom
      (((Spec Y.functionField).presheaf.map
        (eqToHom (genericToScheme_preimage_eq_top Y U).symm).op).hom (a0 * s0)) =
    Y.germToFunctionField U a *
      (Scheme.ΓSpecIso Y.functionField).hom.hom
        (((Spec Y.functionField).presheaf.map
          (eqToHom (genericToScheme_preimage_eq_top Y U).symm).op).hom s0)
  simp only [map_mul]
  rw [← genericApp_value Y U a]

/-- Restriction between nonempty opens leaves the rational function of a
meromorphic section unchanged. -/
theorem meromorphicSectionValue_restrict (Y : Scheme.{u}) [IsIntegral Y]
    {U V : Y.Opens} (i : U ⟶ V) [Nonempty U] [Nonempty V]
    (s : Γ(meromorphicSheaf Y, V)) :
    meromorphicSectionValue Y U ((meromorphicSheaf Y).presheaf.map i.op s) =
      meromorphicSectionValue Y V s := by
  let hU := genericToScheme_preimage_eq_top Y U
  let hV := genericToScheme_preimage_eq_top Y V
  have hmap :
      (Spec Y.functionField).presheaf.map
          ((Opens.map (genericToScheme Y).base).map i).op ≫
        (Spec Y.functionField).presheaf.map (eqToHom hU.symm).op =
          (Spec Y.functionField).presheaf.map (eqToHom hV.symm).op := by
    rw [← Functor.map_comp]
    congr 1
  have hmap' :
      (Spec Y.functionField).presheaf.map
          ((Opens.map (genericToScheme Y).base).map i).op ≫
        ((Spec Y.functionField).presheaf.map (eqToHom hU.symm).op ≫
          (Scheme.ΓSpecIso Y.functionField).hom) =
        (Spec Y.functionField).presheaf.map (eqToHom hV.symm).op ≫
          (Scheme.ΓSpecIso Y.functionField).hom := by
    rw [← Category.assoc, hmap]
  let s0 : Γ(Spec Y.functionField, (genericToScheme Y) ⁻¹ᵁ V) := s
  change (Scheme.ΓSpecIso Y.functionField).hom.hom
      (((Spec Y.functionField).presheaf.map (eqToHom hU.symm).op).hom
        (((Spec Y.functionField).presheaf.map
          ((Opens.map (genericToScheme Y).base).map i).op).hom s0)) =
    (Scheme.ΓSpecIso Y.functionField).hom.hom
      (((Spec Y.functionField).presheaf.map (eqToHom hV.symm).op).hom s0)
  simp only [← ConcreteCategory.comp_apply, Category.assoc]
  rw [hmap']



end Negativity
