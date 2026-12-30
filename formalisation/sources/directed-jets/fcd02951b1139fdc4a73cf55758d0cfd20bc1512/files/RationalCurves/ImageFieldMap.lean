import RationalCurves.CurveCoordinateRing

/-! Constants in the function field come from the structural map
over the original K, independently of the nonempty affine chart. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
set_option maxRecDepth 4200

open AffinePoint Extension
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r : ℕ}

namespace Data.Chart
variable (A : d.Chart n r)


local instance filled (Y : Scheme.{u}) [Nonempty Y] :
    Nonempty (⊤ : Y.Opens) := ⟨⟨Classical.arbitrary Y,trivial⟩⟩

def constantsAt (K : Type u) [Field K] (Y : Scheme.{u}) [Y.Over (Spec (CommRingCat.of K))]
    [IsIntegral Y] : K →+* Y.functionField :=
  (Y.germToFunctionField ⊤).hom.comp (fieldOn K ⊤)

theorem constants_on {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of K))]
    [IsIntegral Y] (U : Y.Opens) [Nonempty U] :
    (Y.germToFunctionField U).hom.comp (fieldOn K U) = constantsAt K Y := by
  apply RingHom.ext
  intro a
  have he : fieldOn K U a =
      Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (fieldOn K (⊤ : Y.Opens) a) :=
    (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map (overField K Y)
      (show (⊤ : Y.Opens) ≤ (overField K Y) ⁻¹ᵁ ⊤ from le_top) (homOfLE (le_top : U ≤ ⊤)).op) (toGlobal a)).symm
  change Y.germToFunctionField U (fieldOn K U a) =
    Y.germToFunctionField ⊤ (fieldOn K ⊤ a)
  rw [he]
  exact Y.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤)) _ _ _

namespace Parametrization
variable {A} (T : A.Parametrization) [IsProper (overField K X)]

theorem image_field :
    T.onImage.comp (fieldOn K A.target) = constantsAt K T.curve.carrier := by
  have he : (T.curve.ι.app A.target).hom.comp (fieldOn K A.target) =
      fieldOn K T.openCurve := by
    have h := scalar_pull (K := K) (g := T.curve.ι) (U := A.target)
      (show T.curve.ι ≫ overField K X = overField K T.curve.carrier from rfl) le_rfl
    rwa [Scheme.Hom.appLE_eq_app] at h
  rw [onImage,RingHom.comp_assoc,he,constants_on]

theorem base_generic (a : K) :
    genericValue T.np (scalars T.p a) = algebraMap K (RatFunc K) a := by
  rw [scalars,RingHom.comp_apply,genericValue_apply]
  exact (IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K) a).symm

theorem toRat_field (a : K) :
    T.toRat (constantsAt K T.curve.carrier a) = algebraMap K (RatFunc K) a := by
  rw [← T.image_field,RingHom.comp_apply,T.generic_pull,
    show T.pull (fieldOn K A.target a) = _ from DFunLike.congr_fun T.pull_field a]
  exact T.base_generic a

theorem toRat_varies :
    ∃ y : T.curve.carrier.functionField, ∀ a : K, T.toRat y ≠ algebraMap K (RatFunc K) a := by
  obtain ⟨j,h⟩ := T.pull_varies
  refine ⟨T.onImage (A.ratioOn j),fun a ha => h a ?_⟩
  apply genericValue_inj T.np
  rw [← T.generic_pull,T.base_generic]
  exact ha

end Parametrization
end Data.Chart
end
end RationalCurves.Cone
