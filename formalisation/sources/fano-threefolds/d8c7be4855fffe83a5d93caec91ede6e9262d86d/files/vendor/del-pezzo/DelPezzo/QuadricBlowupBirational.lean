import MMP.AlgebraicGeometry.MMP.Abundance.Basic
import StacksFrontier.AlgebraicGeometry.BlowUpSeparatedInput.Basic
import StacksFrontier.AlgebraicGeometry.Blowup.Transform.Integral

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DelPezzo

/-- The actual blowup projection is birational in the rational-map sense. Its restriction is
an isomorphism over the dense open complement of the centre. -/
theorem isBirationalMorphism_blowUpToBase_of_ne_bot {X : Scheme.{u}} [IsIntegral X]
    (I : X.IdealSheafData) (hI : I ≠ ⊥) : MMP.Mori.IsBirationalMorphism (blowUpToBase I) := by
  letI : IsIntegral (blowUp I) := isIntegral_blowUp I hI
  let b := blowUpToBase I
  let U : X.Opens := ⟨I.supportᶜ, I.support.isClosed.isOpen_compl⟩
  letI : IsIso (b ∣_ U) := isIso_blowUp_restrict_compl_support I
  let y : U.toScheme := ⟨genericPoint X, genericPoint_notMem_supportSet I hI⟩
  let x : (b ⁻¹ᵁ U).toScheme := (inv (b ∣_ U)) y
  refine MMP.Flips.isBirationalMorphism_of_isIso_resLE b (b ⁻¹ᵁ U) U
    ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ le_rfl ?_
  rw [Scheme.Hom.resLE_eq_morphismRestrict]
  infer_instance

/-- A blowup of an absolutely separated scheme is absolutely separated. -/
theorem isSeparated_blowUp_of_isSeparated {X : Scheme.{u}} [X.IsSeparated]
    (I : X.IdealSheafData) : (blowUp I).IsSeparated := by
  refine ⟨?_⟩
  rw [← terminal.comp_from (blowUpToBase I)]
  exact MorphismProperty.comp_mem (W := @IsSeparated) _ _
    (Stacks.AlgebraicGeometry.BlowUpSeparatedInput.isSeparated_blowUpToBase I)
    Scheme.IsSeparated.isSeparated_terminal_from

end DelPezzo
