import RationalCurves.JetAlgebra.ProperPolynomialExtension
import MiyaokaMori.AlgebraicGeometry.Varieties.Basic.SchemeImageIntegral
import MiyaokaMori.AlgebraicGeometry.Varieties.Curves.IntegralCurve

/-! The actual proper integral image of a nonconstant P1 parameter.
The elementary image-dimension arguments are adapted from first-party
CurveImageDimension/ProperImage with narrow imports. No old bend-and-break
or positivity argument is imported. Rationality is a separate field step. -/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

theorem curve_image_dimension {R Y : Scheme.{u}} [IsIntegral R] [IsIntegral Y]
    (f : R ⟶ Y) [UniversallyClosed f] [Surjective f]
    (hR : topologicalKrullDim R = 1) (hn : ∃ a b, f a ≠ f b) :
    topologicalKrullDim Y = 1 := by
  let _ : PartialOrder Y := specializationOrder Y
  refine (Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))).trans ?_
  let η := f (genericPoint R)
  have hη (y : Y) : y ≤ η := by
    obtain ⟨z,rfl⟩ := f.surjective y
    exact Scheme.le_iff_specializes.mpr ((genericPoint_specializes z).map f.continuous)
  apply le_antisymm
  · apply Order.krullDim_le_one_iff.mpr
    intro y
    by_cases h : y = η
    · exact Or.inr (h.symm ▸ (show IsMax η from fun _ _ => hη _))
    obtain ⟨z,rfl⟩ := f.surjective y
    have hz : z ≠ genericPoint R := fun he => h (congrArg f he)
    have hc : IsClosed ({f z} : Set Y) := by
      simpa only [Set.image_singleton] using f.isClosedMap _ (curve_closed_off_generic hR hz)
    left
    intro t ht
    have et : t = f z := (Scheme.le_iff_specializes.mp ht).mem_closed hc rfl
    exact et.ge
  · apply Order.one_le_krullDim_iff.mpr
    obtain ⟨x,y,hxy⟩ := hn
    by_cases h : f x = η
    · exact ⟨f y,η,lt_of_le_of_ne (hη _) (fun he => hxy (h.trans he.symm))⟩
    exact ⟨f x,η,lt_of_le_of_ne (hη _) h⟩

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [IsProper (X ↘ Spec (CommRingCat.of K))]
  (φ : ProjectiveLine K ⟶ X)
  (hφ : φ ≫ (X ↘ Spec (CommRingCat.of K)) = ProjectiveLine K ↘ Spec (CommRingCat.of K))

include hφ

theorem projective_parameter_isProper : IsProper φ := by
  letI : IsProper (φ ≫ (X ↘ Spec (CommRingCat.of K))) := by
    rw [hφ]
    exact IsProjectiveOver.isProper (ProjectiveLine.asSmoothProjectiveCurve K).projective
  exact IsProper.of_comp φ (X ↘ Spec (CommRingCat.of K))

theorem projective_toImage_isProper [QuasiCompact φ] : IsProper φ.toImage := by
  letI : IsProper φ := projective_parameter_isProper φ hφ
  letI : IsProper (φ.toImage ≫ φ.imageι) := by rw [φ.toImage_imageι]; infer_instance
  exact IsProper.of_comp φ.toImage φ.imageι

theorem projective_image_dimension [QuasiCompact φ] (hn : ∃ a b, φ a ≠ φ b) :
    topologicalKrullDim φ.image = 1 := by
  letI : IsIntegral (ProjectiveLine K) := (ProjectiveLine.asSmoothProjectiveCurve K).isIntegral
  letI : IsIntegral φ.image := φ.isIntegral_image
  letI : IsProper φ.toImage := projective_toImage_isProper φ hφ
  apply curve_image_dimension φ.toImage (ProjectiveLine.asSmoothProjectiveCurve K).dim_one
  obtain ⟨a,b,hab⟩ := hn
  refine ⟨a,b,fun he => hab ?_⟩
  have ht : (φ.toImage ≫ φ.imageι) a = (φ.toImage ≫ φ.imageι) b := congrArg φ.imageι he
  rwa [φ.toImage_imageι] at ht

def projectiveImageCurve (hn : ∃ a b, φ a ≠ φ b) : IntegralCurve K X := by
  letI : IsProper φ := projective_parameter_isProper φ hφ
  letI : IsIntegral (ProjectiveLine K) := (ProjectiveLine.asSmoothProjectiveCurve K).isIntegral
  letI : IsIntegral φ.image := φ.isIntegral_image
  exact { carrier := φ.image, ι := φ.imageι, dim_eq_one := projective_image_dimension φ hφ hn }

def projectiveImageMap (hn : ∃ a b, φ a ≠ φ b) :
    ProjectiveLine K ⟶ (projectiveImageCurve φ hφ hn).carrier := by
  letI : IsProper φ := projective_parameter_isProper φ hφ
  exact φ.toImage

theorem projectiveImageMap_factors (hn : ∃ a b, φ a ≠ φ b) :
    projectiveImageMap φ hφ hn ≫ (projectiveImageCurve φ hφ hn).ι = φ := by
  letI : IsProper φ := projective_parameter_isProper φ hφ
  exact φ.toImage_imageι

theorem projectiveImageMap_over (hn : ∃ a b, φ a ≠ φ b) :
    projectiveImageMap φ hφ hn ≫ ((projectiveImageCurve φ hφ hn).carrier ↘ Spec (CommRingCat.of K)) =
      ProjectiveLine K ↘ Spec (CommRingCat.of K) := by
  letI : IsProper φ := projective_parameter_isProper φ hφ
  change φ.toImage ≫ φ.imageι ≫ (X ↘ Spec (CommRingCat.of K)) = _
  rw [← Category.assoc,φ.toImage_imageι,hφ]

theorem projectiveImageCurve_contains (hn : ∃ a b, φ a ≠ φ b) (a : ProjectiveLine K) :
    ∃ y : (projectiveImageCurve φ hφ hn).carrier, (projectiveImageCurve φ hφ hn).ι y = φ a := by
  letI : IsProper φ := projective_parameter_isProper φ hφ
  refine ⟨φ.toImage a,?_⟩
  change (φ.toImage ≫ φ.imageι) a = φ a
  rw [φ.toImage_imageι]

end
end RationalCurves.JetAlgebra
