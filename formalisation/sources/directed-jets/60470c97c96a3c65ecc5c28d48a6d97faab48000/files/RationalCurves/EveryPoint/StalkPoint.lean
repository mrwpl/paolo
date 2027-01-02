import RationalCurves.EveryPoint.StalkSection
import RationalCurves.EveryPoint.Transport
import Mathlib.AlgebraicGeometry.Birational.RationalMap

/-! The two canonical test points and the base retraction. -/

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.EveryPoint
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4400
set_option maxHeartbeats 1600000

open AffinePoint
variable {B W X : Scheme.{u}} [IsIntegral B] [IsIntegral W]

abbrev genericTest (B : Scheme.{u}) [IsIntegral B] :=
  B.fromSpecStalk (genericPoint B)

theorem point_generic (g : B ⟶ X) {U : X.Opens} (hU : IsAffineOpen U)
    (hg : g (genericPoint B) ∈ U) :
    point hU (atGeneric g U hg) = genericTest B ≫ g := by
  rw [genericTest,← Scheme.SpecMap_stalkMap_fromSpecStalk g,
    ← hU.fromSpecStalk_eq_fromSpecStalk hg,IsAffineOpen.fromSpecStalk,
    ← Spec.map_comp_assoc,Scheme.Hom.germ_stalkMap]
  rfl

theorem marked_base (s : B ⟶ W) (p : W ⟶ B) (e : s ≫ p = 𝟙 B) :
    Spec.map (CommRingCat.ofHom (markedCoefficients s p e)) ≫ genericTest B =
      W.fromSpecStalk (s (genericPoint B)) ≫ p := by
  let h : p (s (genericPoint B)) = genericPoint B :=
    congrArg (fun f : B ⟶ B => f (genericPoint B)) e
  change Spec.map ((B.presheaf.stalkCongr (.of_eq h)).inv ≫
    p.stalkMap (s (genericPoint B))) ≫ B.fromSpecStalk (genericPoint B) = _
  rw [Spec.map_comp,Category.assoc,TopCat.Presheaf.stalkCongr_inv,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk,Scheme.SpecMap_stalkMap_fromSpecStalk]

abbrev intoField (W : Scheme.{u}) [IsIntegral W] (x : W) :=
  algebraMap (W.presheaf.stalk x) W.functionField

theorem partial_generic (f : W.PartialMap X) {x : W} (hx : x ∈ f.domain) :
    Spec.map (CommRingCat.ofHom (intoField W x)) ≫ f.fromSpecStalkOfMem hx =
      f.fromFunctionField := by
  have ha : genericPoint W ∈ f.domain := (genericPoint_specializes x).mem_open f.domain.2 hx
  have h : Spec.map (CommRingCat.ofHom (intoField W x)) ≫
      f.domain.fromSpecStalkOfMem x hx = f.domain.fromSpecStalkOfMem _ ha := by
    rw [← cancel_mono f.domain.ι,Category.assoc,Scheme.Opens.fromSpecStalkOfMem_ι,
      Scheme.Opens.fromSpecStalkOfMem_ι]
    have e : CommRingCat.ofHom (intoField W x) = W.presheaf.stalkSpecializes
        (genericPoint_specializes x) := by
      ext1
      exact RingHom.algebraMap_toAlgebra _
    rw [e,Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  rw [Scheme.PartialMap.fromSpecStalkOfMem,← Category.assoc,h]
  rfl

theorem generic_over (p : W ⟶ B) [IsDominant p] :
    Spec.map (Scheme.dominantFunctionFieldMap p) ≫ genericTest B = genericTest W ≫ p := by
  unfold Scheme.dominantFunctionFieldMap genericTest
  rw [Spec.map_comp,Category.assoc,TopCat.Presheaf.stalkCongr_hom,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk,Scheme.SpecMap_stalkMap_fromSpecStalk]


end
end RationalCurves.EveryPoint
