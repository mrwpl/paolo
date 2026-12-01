import Negativity.FiniteMapDegreeSemanticNormalizationChartMap
import Negativity.NormalizationFiniteChartClosureEquiv
import Negativity.NormalizationFiniteGenericFieldGlobal

/-! The affine integral-closure map, transported to the actual section rings
of the intrinsic normalization schemes. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem dominant_preimage_nonempty
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    (f : C ⟶ B)
    (hmap : f.base (genericPoint C) = genericPoint B)
    (U : B.Opens) [Nonempty U] : Nonempty (f ⁻¹ᵁ U) := by
  have hgen : genericPoint B ∈ U :=
    ((genericPoint_spec B).mem_open_set_iff U.isOpen).mpr
      (by simpa using (show U.carrier.Nonempty from
        let ⟨z⟩ := ‹Nonempty U›; ⟨z.1, z.2⟩))
  exact ⟨⟨genericPoint C, by
    change f.base (genericPoint C) ∈ U
    rw [hmap]
    exact hgen⟩⟩

def dominantNormalizationActualChartMap
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    [QuasiSeparatedSpace C] [QuasiSeparatedSpace B]
    (f : C ⟶ B) [IsFinite f]
    (hmap : f.base (genericPoint C) = genericPoint B)
    (U : B.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    Γ(normalizeScheme B, (normalizeMap B) ⁻¹ᵁ U) →+*
      Γ(normalizeScheme C, (normalizeMap C) ⁻¹ᵁ (f ⁻¹ᵁ U)) := by
  letI : Nonempty (f ⁻¹ᵁ U) := dominant_preimage_nonempty f hmap U
  let V := f ⁻¹ᵁ U
  let hV : IsAffineOpen V := hU.preimage f
  letI : Algebra Γ(B, U) Γ(C, V) := (f.app U).hom.toAlgebra
  letI : Algebra Γ(B, U) B.functionField :=
    (B.germToFunctionField U).hom.toAlgebra
  letI : Algebra Γ(C, V) C.functionField :=
    (C.germToFunctionField V).hom.toAlgebra
  letI : Algebra Γ(B, U) C.functionField :=
    ((C.germToFunctionField V).hom.comp (f.app U).hom).toAlgebra
  letI : IsScalarTower Γ(B, U) Γ(C, V) C.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra Γ(B, U) Γ(normalizeScheme B, (normalizeMap B) ⁻¹ᵁ U) :=
    ((normalizeMap B).app U).hom.toAlgebra
  letI : Algebra Γ(C, V) Γ(normalizeScheme C, (normalizeMap C) ⁻¹ᵁ V) :=
    ((normalizeMap C).app V).hom.toAlgebra
  let eB := normalizationChartIntegralClosureEquiv B U hU
  let eC := normalizationChartIntegralClosureEquiv C V hV
  let g := dominantNormalizationChartMap f hmap U
  exact eC.symm.toRingHom.comp (g.toRingHom.comp eB.toRingHom)

end Negativity
