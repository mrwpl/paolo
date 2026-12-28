import RationalCurves.InvertibleSaturation
import MiyaokaMori.AlgebraicGeometry.Varieties.Smooth.Stacks056s
import MiyaokaMori.RingTheory.RegularLocalRing.RegularLocalRingUfd

/-! The line extension used for the reflexive determinant. Its actual
sections inside the ambient bundle are tested at the generic point. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 3200

variable {X : Scheme.{u}} [IsIntegral X] {K : Type u} [Field K]

theorem saturated_line (p : X ⟶ Spec (CommRingCat.of K)) [Smooth p]
    (E : X.Modules) [E.IsLocallyFree] [E.IsFiniteType]
    (W : Submodule X.functionField (E.stalk (genericPoint X)))
    (h : Module.finrank X.functionField W = 1) :
    (genericSaturation E W).IsLineBundle ∧
    ∀ U : X.Opens, ∀ s : Γ(E,U),
      (∃ t, (genericSaturation.ι E W).app U t = s) ↔
        ∀ hη : genericPoint X ∈ U, E.presheaf.germ U _ hη s ∈ W := by
  letI : X.Over (Spec (CommRingCat.of K)) := ⟨p⟩
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have reg := isRegular_of_smoothOver (k := K) X (show Smooth p from inferInstance)
  refine ⟨Primitive.invertible E W (fun x => ?_) h,fun U s => ?_⟩
  · have := reg.isRegularLocalRing_stalk x
    exact IsRegularLocalRing.uniqueFactorizationMonoid _
  · constructor
    · rintro ⟨t,rfl⟩
      exact t.property
    · exact fun hs => ⟨⟨s,hs⟩,rfl⟩

#check @saturated_line
#print axioms saturated_line
#print axioms Primitive.relation
#print axioms Primitive.divisible
#print axioms Primitive.common
#print axioms Primitive.free
#print axioms Primitive.line
#print axioms Primitive.detect
#print axioms Primitive.stalk
#print axioms Primitive.invertible

end
end RationalCurves
