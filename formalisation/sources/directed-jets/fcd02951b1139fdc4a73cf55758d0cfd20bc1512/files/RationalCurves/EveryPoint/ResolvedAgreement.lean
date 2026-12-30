import RationalCurves.EveryPoint.GenericTransport
import RationalCurves.EveryPoint.GenericExtension

/-! Read the equation on the resolution over the function field,
without weakening agreement to agreement on closed points. -/
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.EveryPoint
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4400
set_option maxHeartbeats 1600000

variable {S W X : Scheme.{u}} [IsIntegral S] [IsIntegral W]
    (β : S ⟶ W) [IsDominant β]
    (φ : W.PartialMap X) (g : S ⟶ X)

theorem generic_agreement (h : (β ⁻¹ᵁ φ.domain).ι ≫ g = (β ∣_ φ.domain) ≫ φ.hom) :
    genericTest S ≫ g = Spec.map (Scheme.dominantFunctionFieldMap β) ≫ φ.fromFunctionField := by
  have hw : genericPoint W ∈ φ.domain :=
    (genericPoint_specializes _).mem_open φ.domain.2 φ.dense_domain.nonempty.choose_spec
  have hs : genericPoint S ∈ β ⁻¹ᵁ φ.domain := by
    change β (genericPoint S) ∈ φ.domain
    rwa [Scheme.dominantMap_genericPoint]
  let l := (β ⁻¹ᵁ φ.domain).fromSpecStalkOfMem _ hs
  have eq : l ≫ (β ∣_ φ.domain) =
      Spec.map (Scheme.dominantFunctionFieldMap β) ≫ φ.domain.fromSpecStalkOfMem _ hw := by
    rw [← cancel_mono φ.domain.ι,Category.assoc,morphismRestrict_ι,← Category.assoc]
    rw [Category.assoc (Spec.map _),Scheme.Opens.fromSpecStalkOfMem_ι]
    rw [Scheme.Opens.fromSpecStalkOfMem_ι]
    exact (generic_over β).symm
  rw [genericTest,← (β ⁻¹ᵁ φ.domain).fromSpecStalkOfMem_ι _ hs,Category.assoc,h,← Category.assoc,eq,
    Category.assoc]
  rfl

theorem resolution_field {T : Scheme.{u}} [T.IsSeparated] (a : S ⟶ T) (b : W ⟶ T) (c : X ⟶ T)
    (hb : β ≫ b = a) (hf : φ.hom ≫ c = φ.domain.ι ≫ b)
    (hg : genericTest S ≫ g = Spec.map (Scheme.dominantFunctionFieldMap β) ≫ φ.fromFunctionField) :
    g ≫ c = a := by
  have h : φ.fromFunctionField ≫ c = genericTest W ≫ b := by
    rw [Scheme.PartialMap.fromFunctionField,Scheme.PartialMap.fromSpecStalkOfMem,
      Category.assoc,hf,Scheme.Opens.fromSpecStalkOfMem_ι_assoc]
  haveI := test_dominant S
  apply ext_of_isDominant (genericTest S)
  rw [← Category.assoc,hg,Category.assoc,h,← Category.assoc,generic_over,Category.assoc,hb]


end
end RationalCurves.EveryPoint
