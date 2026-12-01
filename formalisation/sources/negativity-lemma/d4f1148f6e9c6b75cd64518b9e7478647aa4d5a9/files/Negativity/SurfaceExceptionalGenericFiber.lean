import Negativity.PushforwardSemanticStalkOverring
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.Algebra.Field.Equiv

/-! A birational morphism between integral schemes has no nongeneric
point over the target's generic point. This excludes codimension-zero
images when selecting an exceptional prime on a surface. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem birational_preimage_genericPoint_eq_genericPoint
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    (f : Y ⟶ X) (hf : IsBirationalMorphism f) (y : Y)
    (hy : f.base y = genericPoint X) :
    y = genericPoint Y := by
  let φ := birationalMorphism_stalkToTargetField f hf y
  have htargetSurj :
      Function.Surjective
        (algebraMap (X.presheaf.stalk (f.base y)) X.functionField) := by
    rw [hy]
    intro a
    refine ⟨a, ?_⟩
    change (X.presheaf.stalkSpecializes
      ((genericPoint_spec X).specializes trivial)).hom a = a
    simpa using congrArg (fun g :
      X.presheaf.stalk (genericPoint X) ⟶
        X.presheaf.stalk (genericPoint X) => g.hom a)
      (X.presheaf.stalkSpecializes_refl (genericPoint X))
  have hφsurj : Function.Surjective φ := by
    intro a
    obtain ⟨b, hb⟩ := htargetSurj a
    refine ⟨f.stalkMap y b, ?_⟩
    have hcomp := birationalMorphism_stalkToTargetField_comp_stalkMap f hf y
    exact (congrArg (fun h : (X.presheaf.stalk (f.base y)) →+* X.functionField =>
      h b) hcomp).trans hb
  have hφinj : Function.Injective φ :=
    birationalMorphism_stalkToTargetField_injective f hf y
  let e : (Y.presheaf.stalk y) ≃+* X.functionField :=
    RingEquiv.ofBijective φ ⟨hφinj, hφsurj⟩
  have hfield : IsField (Y.presheaf.stalk y) :=
    e.toMulEquiv.isField (Field.toIsField X.functionField)
  have hcoheight : coheight y = 0 := by
    have hzero : (↑(coheight y) : WithBot ℕ∞) = 0 := by
      calc
      (↑(coheight y) : WithBot ℕ∞) = ringKrullDim (Y.presheaf.stalk y) :=
        (ringKrullDim_stalk_eq_coheight y).symm
      _ = 0 := ringKrullDim_eq_zero_of_isField hfield
    exact_mod_cast hzero
  letI : PartialOrder Y := specializationOrder Y
  exact (coheight_eq_zero.mp hcoheight).eq_top

end Negativity
