import RationalCurves.EveryPoint.ConnectedMotion
import MiyaokaMori.AlgebraicGeometry.Morphisms.ConstantMorphism
import MiyaokaMori.AlgebraicGeometry.Varieties.Basic.VarietySchemeAccessors
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! Motion on the generic ruling is detected above every dense open
of the base by closed points. This also works in positive characteristic. -/

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.EveryPoint
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4400
set_option maxHeartbeats 1600000

variable {K : Type u} [Field K] [IsAlgClosed K] {B : SmoothProjectiveCurve K}
    {S : SmoothProjectiveSurface K} {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of K))] [IsProper (X ↘ Spec (CommRingCat.of K))]
    (p : S.toScheme ⟶ B.carrier) [Surjective p] [p.IsOver (Spec (CommRingCat.of K))]
    (f : B.carrier ⟶ X)
    (g : S.toScheme ⟶ X) [g.IsOver (Spec (CommRingCat.of K))]

theorem closed_motion (hf : f ≫ X ↘ Spec (CommRingCat.of K) =
      B.carrier ↘ Spec (CommRingCat.of K)) (hn : g ≠ p ≫ f)
    (U : B.carrier.Opens) (hU : (U : Set B.carrier).Nonempty) :
    ∃ a : S.toScheme, p a ∈ U ∧ IsClosed ({p a} : Set B.carrier) ∧ g a ≠ f (p a) := by
  have hsp : IsProper (S.toScheme ↘ Spec (CommRingCat.of K)) :=
    IsProjectiveOver.isProper S.toSmoothProjectiveVariety.projective
  have hcp : IsProper (p ≫ B.carrier ↘ Spec (CommRingCat.of K)) := by
    rw [comp_over]; exact hsp
  haveI : IsProper (B.carrier ↘ Spec (CommRingCat.of K)) := IsProjectiveOver.isProper B.projective
  have hp : IsProper p := IsProper.of_comp _ (B.carrier ↘ Spec (CommRingCat.of K))
  have hcg : IsProper (g ≫ X ↘ Spec (CommRingCat.of K)) := by
    rw [comp_over]; exact hsp
  have hne : ((p ⁻¹ᵁ U) : Set S.toScheme).Nonempty := by
    obtain ⟨y,hy⟩ := hU
    obtain ⟨a,ha⟩ := p.surjective y
    exact ⟨a,show p a ∈ U from ha.symm ▸ hy⟩
  by_contra he
  apply hn
  apply AlgebraicGeometry.ext_of_apply_eq (X ↘ Spec (CommRingCat.of K)) _
    (p ⁻¹ᵁ U).2.isLocallyClosed ((p ⁻¹ᵁ U).2.dense hne)
  · intro a ha hcl
    have hc := p.isClosedMap _ hcl
    rw [Set.image_singleton] at hc
    exact Classical.byContradiction fun h => he ⟨a,ha,hc,h⟩
  · rw [Category.assoc,hf,comp_over,comp_over]


end
end RationalCurves.EveryPoint
