import RationalCurves.GeneralImagePoint
import MiyaokaMori.AlgebraicGeometry.Varieties.Basic.SchemeImageIntegral
import MiyaokaMori.AlgebraicGeometry.Varieties.Curves.IntegralCurve

/-! The dimension of a nonconstant closed image of an integral
curve. The proof uses specializations, so does not require separability. -/
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Extension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 3200

theorem dim_image {R Y : Scheme.{u}} [IsIntegral R] [IsIntegral Y]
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
    have e : z ≠ genericPoint R := fun he => h (congrArg f he)
    have hc : IsClosed ({f z} : Set Y) := by
      simpa only [Set.image_singleton] using f.isClosedMap _ (CurveDegree.closed_off_generic hR e)
    left
    intro t ht
    have et : t = f z := (Scheme.le_iff_specializes.mp ht).mem_closed hc rfl
    exact et.ge
  · apply Order.one_le_krullDim_iff.mpr
    obtain ⟨x,y,hxy⟩ := hn
    by_cases e : f x = η
    · exact ⟨f y,η,lt_of_le_of_ne (hη _) (fun h => hxy (e.trans h.symm))⟩
    exact ⟨f x,η,lt_of_le_of_ne (hη _) e⟩

end
end RationalCurves.Extension
