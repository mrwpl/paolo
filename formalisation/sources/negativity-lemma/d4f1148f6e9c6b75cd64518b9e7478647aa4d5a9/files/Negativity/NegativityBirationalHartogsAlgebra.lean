import Negativity.NegativityBirationalHartogsSections

/-! An already surjective algebra map remains an isomorphism onto its
integral closure. This transports the proper-birational section result to
the chart rings of Mathlib's relative normalization. -/

noncomputable section

namespace Negativity

theorem integralClosure_algebraMap_bijective_of_bijective
    {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (h : Function.Bijective (algebraMap R B)) :
    Function.Bijective (algebraMap R (integralClosure R B)) := by
  constructor
  · intro a b hab
    apply h.1
    exact congrArg Subtype.val hab
  · intro z
    obtain ⟨r, hr⟩ := h.2 z.1
    refine ⟨r, ?_⟩
    apply Subtype.ext
    exact hr

end Negativity
