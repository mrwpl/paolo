import RationalCurves.EveryPoint.LineField
import RationalCurves.EveryPoint.VerticalGeneric
import MiyaokaMori.AlgebraicGeometry.Varieties.Curves.SmoothRationalCurve
import MiyaokaMori.AlgebraicGeometry.Morphisms.ConstantMorphism

/-! The actual closed image of the first moving component. Rationality
is over the original field, even for an inseparable parametrization. -/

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
open Data.Chart Extension
variable {K : Type u} [Field K] {X S : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
    [S.Over (Spec (CommRingCat.of K))] [IsProper (overField K X)]
    (D : IntegralCurve K S) (Z : IntegralCurve K X)

theorem component_image (a : D.carrier ⟶ X)
    (ha : a ≫ overField K X = overField K D.carrier)
    (hn : ¬ IsConstantMorphism a) :
    ∃ (Z : IntegralCurve K X) (π : D.carrier ⟶ Z.carrier), Surjective π ∧
      π ≫ Z.ι = a ∧ π ≫ overField K Z.carrier = overField K D.carrier := by
  have : IsProper (a ≫ overField K X) := by rw [ha]; exact D.isProper
  have : IsProper a := IsProper.of_comp a (overField K X)
  have : IsProper (a.toImage ≫ a.imageι) := by rw [a.toImage_imageι]; infer_instance
  have : IsProper a.toImage := IsProper.of_comp _ a.imageι
  have : IsIntegral a.image := a.isIntegral_image
  have h : topologicalKrullDim a.image = 1 := by
    apply dim_image a.toImage D.dim_eq_one
    by_contra! h
    apply hn
    refine ⟨a (genericPoint D.carrier),fun x => ?_⟩
    have e : (a.toImage ≫ a.imageι) x = (a.toImage ≫ a.imageι) (genericPoint D.carrier) :=
      congrArg a.imageι (h x _)
    rwa [a.toImage_imageι] at e
  let C : IntegralCurve K X := { carrier := a.image, ι := a.imageι, dim_eq_one := h }
  exact ⟨C,a.toImage,inferInstanceAs (Surjective a.toImage),a.toImage_imageι,
    (a.toImage_imageι_assoc _).trans ha⟩

theorem image_rational (hd : D.IsSmoothRational)
    (π : D.carrier ⟶ Z.carrier) [IsDominant π]
    (hπ : π ≫ overField K Z.carrier = overField K D.carrier) :
    IsRational K Z := by
  obtain ⟨e,he⟩ := hd
  let ι := e.inv ≫ π
  have hι : ι ≫ overField K Z.carrier = overField K (ProjectiveLine K) := by
    unfold ι
    rw [Category.assoc,hπ]
    change e.inv ≫ (D.carrier ↘ Spec (CommRingCat.of K)) = _
    rw [← he,Iso.inv_hom_id_assoc]
  haveI : IsIntegral (ProjectiveLine K) := (ProjectiveLine.asSmoothProjectiveCurve K).isIntegral
  have : IsDominant ι := by unfold ι; infer_instance
  obtain ⟨k,hk⟩ := line_field K
  let f := k.comp (Scheme.dominantFunctionFieldMap ι).hom
  have hf (a : K) : f (constantsAt K Z.carrier a) = algebraMap K (RatFunc K) a := by
    exact (congrArg k (DFunLike.congr_fun (base_constants ι hι) a)).trans (hk a)
  apply luroth _ f hf
  by_contra! h
  letI := (constantsAt K Z.carrier).toAlgebra
  have : Algebra.IsAlgebraic K Z.carrier.functionField := by
    constructor
    intro x
    obtain ⟨a,ha⟩ := h x
    have hxa : x = algebraMap K Z.carrier.functionField a := f.injective (ha.trans (hf a).symm)
    rw [hxa]
    exact isAlgebraic_algebraMap _
  have : IsProper (overField K Z.carrier) := Z.isProper
  have h₁ : Algebra.trdeg K Z.carrier.functionField = 1 :=
    field_trdeg (K := K) Z.carrier Z.dim_eq_one
  exact one_ne_zero (h₁.symm.trans trdeg_eq_zero)

end EveryPoint
end
end RationalCurves
