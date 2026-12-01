import Negativity.Projectivity

/-!
The divisor-language relative-ampleness criterion holds for the identity
morphism, using the trivial Cartier divisor and its constant unit section.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem identity_isProjectiveMorphism
    (Y : Scheme.{u}) [IsIntegral Y] [IsLocallyNoetherian Y] :
    IsProjectiveMorphism (𝟙 Y) := by
  have hordOne (z : Y) : Y.ord (1 : Y.functionField) z = 0 := by
    haveI : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, by simp⟩⟩
    simpa using Y.ord_of_isUnit (f := (1 : Γ(Y, ⊤))) isUnit_one
      (by simp : z ∈ (⊤ : Y.Opens))
  have hzero : IsCartier (0 : QWeilDivisor Y) := by
    intro y
    refine ⟨⊤, by simp, 1, one_ne_zero, ?_⟩
    intro z hz
    simp [hordOne]
  have hample : IsRelativelyAmpleCartier (𝟙 Y) (0 : QWeilDivisor Y) := by
    intro V hV y hy
    refine ⟨1, by omega, 1, one_ne_zero, ?_, V, hV, ?_, ?_⟩
    · intro z hz
      simp [sectionOrder, hordOne]
    · simp at hy ⊢
      exact hy
    · intro z
      constructor
      · intro hz
        refine ⟨V, hz, ?_, ?_⟩
        · simp
        · intro w hw
          simp [sectionOrder, hordOne]
      · rintro ⟨U, hzU, hUV, hord⟩
        exact hUV (by simpa using hzU)
  exact { toIsProper := inferInstance, exists_ample_cartier := ⟨0, hzero, hample⟩ }

end Negativity
