import Negativity.TargetInterface

/-!
The elementary fiber uniqueness consequence of an isomorphism on a base
neighborhood. Stacks 33.17.3 supplies such neighborhoods at codimension-one
normal target points, but that geometric theorem is not assumed here.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem existsUnique_preimage_of_isIso_morphismRestrict
    {Y X : Scheme.{u}} (f : Y ⟶ X) (V : X.Opens)
    [IsIso (f ∣_ V)] (x : X) (hx : x ∈ V) :
    ∃! y : Y, f.base y = x := by
  let xv : V := ⟨x, hx⟩
  obtain ⟨yv, hyv⟩ :=
    (ConcreteCategory.bijective_of_isIso (f ∣_ V).base).2 xv
  let y : Y := yv.1
  have hyV : y ∈ f ⁻¹ᵁ V := yv.2
  have hy : f.base y = x := by
    simpa only [morphismRestrict_base_coe] using congrArg Subtype.val hyv
  refine ⟨y, hy, ?_⟩
  intro z hz
  have hzV : z ∈ f ⁻¹ᵁ V := by simpa [hz] using hx
  have hzeq : (f ∣_ V) ⟨z, hzV⟩ = xv := by
    exact Subtype.ext ((morphismRestrict_base_coe f V ⟨z, hzV⟩).trans hz)
  have h : (⟨z, hzV⟩ : f ⁻¹ᵁ V) = yv :=
    (ConcreteCategory.bijective_of_isIso (f ∣_ V).base).1 (hzeq.trans hyv.symm)
  exact congrArg Subtype.val h

end Negativity
