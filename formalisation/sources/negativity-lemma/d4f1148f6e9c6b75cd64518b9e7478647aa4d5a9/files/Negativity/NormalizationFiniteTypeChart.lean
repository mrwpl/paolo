import Negativity.NormalizationFiniteDiagram
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! Finite-type transfer from a proper curve over a field to each affine
coordinate ring, followed by finiteness of the normalization-diagram map. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- The intrinsic normalization diagram is finite on each nonempty affine
chart of a proper integral curve of dimension one over any field. -/
theorem normalizationDiagram_finite_of_proper_curve
    (k : Type u) [Field k]
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    ((genericToScheme C).normalizationDiagramMap.app (.op U)).hom.Finite := by
  let A := Γ(C, U)
  let e : Γ(Spec (.of k), ⊤) ≃+* k :=
    (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  let ρ : k →+* A := (sC.appLE ⊤ U (by simp)).hom.comp e.symm.toRingHom
  letI : Algebra k A := ρ.toAlgebra
  have hρ : ρ.FiniteType := by
    exact (sC.finiteType_appLE (isAffineOpen_top _) hU (by simp)).comp
      e.symm.finite.finiteType
  letI : Algebra.FiniteType k A :=
    RingHom.finiteType_algebraMap.mp hρ
  exact normalizationDiagram_finite_of_affine_finiteType k C hC U hU

/-- The normalization-diagram map is finite also on the empty affine chart;
its target ring is then the zero ring. -/
theorem normalizationDiagram_finite_of_proper_curve_all
    (k : Type u) [Field k]
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (U : C.Opens) (hU : IsAffineOpen U) :
    ((genericToScheme C).normalizationDiagramMap.app (.op U)).hom.Finite := by
  by_cases hne : Nonempty U
  · letI : Nonempty U := hne
    exact normalizationDiagram_finite_of_proper_curve k C sC hC U hU
  · have hbot : U = ⊥ := by
      apply le_antisymm
      · intro x hx
        exact False.elim (hne ⟨⟨x, hx⟩⟩)
      · exact bot_le
    subst U
    let A := Γ(C, ⊥)
    let S := Γ(Spec C.functionField, (genericToScheme C) ⁻¹ᵁ (⊥ : C.Opens))
    have hs : Subsingleton
        Γ(Spec C.functionField, (genericToScheme C) ⁻¹ᵁ (⊥ : C.Opens)) := by
      simpa using (inferInstance : Subsingleton Γ(Spec C.functionField, ⊥))
    letI : Subsingleton S := hs
    letI : Algebra A S := ((genericToScheme C).app ⊥).hom.toAlgebra
    letI : Subsingleton (integralClosure A S) :=
      ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩
    change (algebraMap A (integralClosure A S)).Finite
    exact RingHom.Finite.of_surjective _ (fun x => ⟨0, Subsingleton.elim _ _⟩)

end Negativity
