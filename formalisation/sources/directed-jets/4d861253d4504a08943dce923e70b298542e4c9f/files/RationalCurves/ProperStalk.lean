import Mathlib.AlgebraicGeometry.ValuativeCriterion
import MiyaokaMori.AlgebraicGeometry.Morphisms.RationalMapMemDomainOfStalk

/-! Apply the valuative criterion at each valuation stalk. -/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Extension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 3200

variable {R Y S : Scheme.{u}} [R.Over S] [Y.Over S] [IsIntegral R]
    [IsProper (Y ↘ S)] (G : R.PartialMap Y)
    (hg : G.hom ≫ Y ↘ S = G.domain.ι ≫ R ↘ S)

include hg in
theorem at_stalk (x : R) [ValuationRing (R.presheaf.stalk x)] :
    x ∈ G.toRationalMap.domain := by
  have he : G.fromFunctionField ≫ Y ↘ S = R.fromSpecStalk (genericPoint R) ≫ R ↘ S := by
    rw [Scheme.PartialMap.fromFunctionField,Scheme.PartialMap.fromSpecStalkOfMem,
      Category.assoc,hg,Scheme.Opens.fromSpecStalkOfMem_ι_assoc]
  let a := CommRingCat.ofHom (algebraMap (R.presheaf.stalk x) R.functionField)
  have ha : a = R.presheaf.stalkSpecializes (genericPoint_specializes x) := by
    ext1
    exact RingHom.algebraMap_toAlgebra _
  have h : ValuativeCriterion.Existence (Y ↘ S) := by
    have hu : UniversallyClosed (Y ↘ S) := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at hu
    exact hu.1
  have sq : CommSq G.fromFunctionField (Spec.map a) (Y ↘ S) (R.fromSpecStalk x ≫ R ↘ S) := by
    constructor
    rw [he,ha,Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]
  obtain ⟨l,hl,hl'⟩ := (h { R := R.presheaf.stalk x, K := R.functionField, i₁ := G.fromFunctionField, i₂ := R.fromSpecStalk x ≫ R ↘ S, commSq := sq }).exists_lift
  exact G.toRationalMap.mem_domain_of_fromSpecStalk (S := S) x l hl' hl

end
end RationalCurves.Extension
