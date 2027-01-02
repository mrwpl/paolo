import RationalCurves.EveryPoint.StalkPoint

/-! A ratio outside the coefficient field makes the generic image
different from that of the marked section pulled up the ruling. -/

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

theorem diagonal_distinct (s : B ⟶ W) (p : W ⟶ B) (e : s ≫ p = 𝟙 B)
    (f : B ⟶ X) (φ : W.PartialMap X) (hx : s (genericPoint B) ∈ φ.domain)
    (hm : Spec.map (s.stalkMap (genericPoint B)) ≫ φ.fromSpecStalkOfMem hx =
        genericTest B ≫ f)
    {U : X.Opens} (hU : IsAffineOpen U)
    (δ : Γ(X,U) →+* W.presheaf.stalk (s (genericPoint B)))
    (he : φ.fromSpecStalkOfMem hx = point hU δ)
    (q : Γ(X,U)) (hq : ∀ a : B.functionField, δ q ≠ markedCoefficients s p e a) :
    φ.fromFunctionField ≠ genericTest W ≫ p ≫ f := by
  intro h
  let x := s (genericPoint B)
  let a := intoField W x
  let k := markedCoefficients s p e
  let r := (s.stalkMap (genericPoint B)).hom
  have hm' : Spec.map (CommRingCat.ofHom a) ≫ Spec.map (CommRingCat.ofHom k) ≫
      Spec.map (CommRingCat.ofHom r) ≫ φ.fromSpecStalkOfMem hx =
      genericTest W ≫ p ≫ f := by
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (markedCoefficients s p e)) ≫
      Spec.map (s.stalkMap (genericPoint B)) ≫ φ.fromSpecStalkOfMem hx = _
    rw [hm,← Category.assoc _ (genericTest B),marked_base,Category.assoc,
      ← Category.assoc]
    exact congrArg (fun z => z ≫ p ≫ f)
      (Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x))
  have eq := (partial_generic φ hx).trans (h.trans hm'.symm)
  change Spec.map (CommRingCat.ofHom a) ≫ _ = _ at eq
  rw [he,change_ring,change_ring,change_ring,change_ring] at eq
  have eq' := DFunLike.congr_fun (point_inj hU eq) q
  exact hq (r (δ q)) (IsFractionRing.injective (W.presheaf.stalk x) W.functionField eq')


end
end RationalCurves.EveryPoint
