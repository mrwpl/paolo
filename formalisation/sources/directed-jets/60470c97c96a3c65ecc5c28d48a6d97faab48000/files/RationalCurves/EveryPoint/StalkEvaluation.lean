import RationalCurves.EveryPoint.Transport
import MiyaokaMori.AlgebraicGeometry.Varieties.FunctionField.CurveStalkFunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! The three evaluations of regular functions needed to specialize
a one-form. All scalar maps are the given structure maps over K. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
open scoped AlgebraicGeometry
universe u
namespace RationalCurves
open Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4600

namespace EveryPoint
open Data.Chart

variable {K : Type u} [Field K] {X S Y : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
    [S.Over (Spec (CommRingCat.of K))]

def stalkK (K : Type u) [Field K] {S : Scheme.{u}} [S.Over (Spec (CommRingCat.of K))]
    (x : S) : K →+* S.presheaf.stalk x :=
  (S.presheaf.germ ⊤ x trivial).hom.comp (fieldOn K ⊤)

theorem germ_constant (x : S) (U : S.Opens) (hx : x ∈ U) :
    (S.presheaf.germ U x hx).hom.comp (fieldOn K U) = stalkK K x := by
  apply RingHom.ext
  intro c
  have h : fieldOn K U c =
      S.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (fieldOn K (⊤ : S.Opens) c) :=
    (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map (overField K S)
      (show (⊤ : S.Opens) ≤ (overField K S) ⁻¹ᵁ ⊤ from le_top)
        (homOfLE (le_top : U ≤ ⊤)).op) (toGlobal c)).symm
  rw [RingHom.comp_apply,h,S.presheaf.germ_res_apply]
  rfl

theorem stalk_smooth [Smooth (overField K S)] (x : S) : (stalkK K x).FormallySmooth := by
  obtain ⟨U,a,hx,_⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens
    (show x ∈ (⊤ : S.Opens) from trivial)
  have ha : IsAffineOpen U := a
  rw [← germ_constant x U hx]
  have he : (fieldOn K U).Smooth := RingHom.Smooth.comp
    (RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv))
    ((overField K S).smooth_appLE (isAffineOpen_top _) ha le_top)
  apply he.formallySmooth.comp
  letI := S.presheaf.algebra_section_stalk ⟨x,hx⟩
  let P := (ha.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
  have : IsLocalization P (S.presheaf.stalk x) := ha.isLocalization_stalk ⟨x,hx⟩
  exact show (algebraMap Γ(S,U) (S.presheaf.stalk x)).FormallySmooth from
    RingHom.formallySmooth_algebraMap.mpr (.of_isLocalization P)

def valueAt (g : S ⟶ X) (x : S) (U : X.Opens) (hx : g x ∈ U) :
    Γ(X,U) →+* S.presheaf.stalk x :=
  (S.presheaf.germ (g ⁻¹ᵁ U) _ hx).hom.comp (g.app U).hom

theorem valueAt_K (g : S ⟶ X) (x : S) (U : X.Opens) (hx : g x ∈ U)
    (hg : g ≫ overField K X = overField K S) :
    (valueAt g x U hx).comp (fieldOn K U) = stalkK K x := by
  have h := scalar_pull (U := U) hg le_rfl
  rw [Scheme.Hom.appLE_eq_app] at h
  rw [valueAt,RingHom.comp_assoc,h,germ_constant]

theorem valueAt_special [IsIntegral Y] (j : Y ⟶ S) (g : S ⟶ X) (U : X.Opens)
    (h : (j ≫ g) (genericPoint Y) ∈ U) :
    (j.stalkMap (genericPoint Y)).hom.comp (valueAt g (j (genericPoint Y)) U h) = atGeneric (j ≫ g) U h := by
  apply RingHom.ext
  intro a
  change j.stalkMap (genericPoint Y) (S.presheaf.germ (g ⁻¹ᵁ U) (j (genericPoint Y)) h (g.app U a)) = _
  erw [j.germ_stalkMap_apply]
  rfl

variable [IsIntegral S]

theorem stalk_into_constants (x : S) :
    (algebraMap (S.presheaf.stalk x) S.functionField).comp (stalkK K x) = constantsAt K S := by
  apply RingHom.ext
  intro a
  change S.presheaf.stalkSpecializes (genericPoint_specializes x)
    (S.presheaf.germ ⊤ x trivial (fieldOn K ⊤ a)) = _
  rw [S.presheaf.germ_stalkSpecializes_apply]
  rfl

theorem valueAt_generic (g : S ⟶ X) (x : S) (U : X.Opens)
    (hx : g x ∈ U) (hg : g (genericPoint S) ∈ U) :
    (algebraMap (S.presheaf.stalk x) S.functionField).comp (valueAt g x U hx) =
      atGeneric g U hg := by
  apply RingHom.ext
  intro a
  change S.presheaf.stalkSpecializes (genericPoint_specializes x)
    (S.presheaf.germ (g ⁻¹ᵁ U) x hx (g.app U a)) = _
  rw [S.presheaf.germ_stalkSpecializes_apply]
  rfl

end EveryPoint
end
end RationalCurves
