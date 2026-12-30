import MiyaokaMori.AlgebraicGeometry.Varieties.FunctionField.CurveStalkFunctionField
import RationalCurves.EveryPoint.LocalParameter

/-! Keep both the residue map at the generic mark and the actual
function-field embedding of the projection in the same diagram. -/

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.EveryPoint
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4400
set_option maxHeartbeats 1600000

variable {B W : Scheme.{u}} [IsIntegral B] (s : B ⟶ W) (p : W ⟶ B) (e : s ≫ p = 𝟙 B)

def markedCoefficients (e : s ≫ p = 𝟙 B) :
    B.functionField →+* W.presheaf.stalk (s (genericPoint B)) :=
  ((B.presheaf.stalkCongr (.of_eq (show p (s (genericPoint B)) = genericPoint B from
    congrArg (fun h : B ⟶ B => h (genericPoint B)) e))).inv ≫
    p.stalkMap (s (genericPoint B))).hom

theorem marked_left :
    (s.stalkMap (genericPoint B)).hom.comp (markedCoefficients s p e) =
      RingHom.id B.functionField := by
  let h : (s ≫ p) (genericPoint B) = genericPoint B :=
    congrArg (fun f : B ⟶ B => f (genericPoint B)) e
  change ((B.presheaf.stalkCongr (.of_eq h)).inv ≫
    p.stalkMap (s (genericPoint B)) ≫ s.stalkMap (genericPoint B)).hom = _
  rw [← Scheme.Hom.stalkMap_comp,Scheme.Hom.stalkMap_congr_hom _ _ e,
    Scheme.Hom.stalkMap_id]
  let i := B.presheaf.stalkCongr (.of_eq h)
  change (i.inv ≫ i.hom ≫ 𝟙 _).hom = _
  rw [Category.comp_id,Iso.inv_hom_id]
  rfl

theorem marked_into_field [IsIntegral W] [IsDominant p] :
    (algebraMap (W.presheaf.stalk (s (genericPoint B))) W.functionField).comp
      (markedCoefficients s p e) = (Scheme.dominantFunctionFieldMap p).hom := by
  let h : p (s (genericPoint B)) = genericPoint B :=
    congrArg (fun f : B ⟶ B => f (genericPoint B)) e
  let i := B.presheaf.stalkCongr (.of_eq h)
  have h₁ : (algebraMap (B.presheaf.stalk (p (s (genericPoint B)))) B.functionField) =
      i.hom.hom := rfl
  apply RingHom.ext
  intro a
  change algebraMap _ W.functionField (p.stalkMap _ (i.inv a)) = _
  rw [← Scheme.dominantFunctionFieldMap_algebraMap p,h₁]
  exact congrArg (Scheme.dominantFunctionFieldMap p) (ConcreteCategory.congr_hom i.inv_hom_id a)


end
end RationalCurves.EveryPoint
