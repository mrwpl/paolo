import Negativity.DegreeSemanticAmbientPullbackGenericRestrict
import Negativity.DegreeSemanticAmbientPullbackLocalFrameGeneric
import Negativity.DegreeSemanticAmbientPullbackFramePullback

/-! The pulled Cartesian generator-change unit is the generic coordinate
of the distinguished meromorphic frame against the local pulled chart frame. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Divisors

namespace Negativity

universe u

theorem CartierPresentation.exists_pullbackAssociated_genericCoordinate
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsLocallyNoetherian C]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (i : C ⟶ Y) (y₀ : Y)
    (h₀ : i.base (genericPoint C) ∈ P.chart y₀)
    (c : C) (W : Y.affineOpens)
    (hW₀ : W.1 ≤ P.chart y₀)
    (hWy : W.1 ≤ P.chart (i.base c))
    (hηW : i.base (genericPoint C) ∈ W.1) :
    let N := (Scheme.Modules.pullback i).obj P.associatedModuleSheaf
    letI : Nonempty W.1 := ⟨⟨i.base (genericPoint C), hηW⟩⟩
    letI : Nonempty (i ⁻¹ᵁ W.1) := ⟨⟨genericPoint C, hηW⟩⟩
    ∃ a : Γ(Y, W.1), IsUnit a ∧
      Y.germToFunctionField W.1 a = P.equation (i.base c) / P.equation y₀ ∧
      P.pullbackAssociated_genericFrame i y₀ h₀ =
        C.germToFunctionField (i ⁻¹ᵁ W.1) (i.app W.1 a) •
          toGenericStalk N c
            (N.presheaf.germ (i ⁻¹ᵁ P.chart (i.base c)) c (P.mem_chart _)
              (Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackUnitSections
                i P.associatedModuleSheaf (P.chart (i.base c))
                (P.associatedChartSectionsEquivAll (i.base c) le_rfl 1))) := by
  let η := genericPoint C
  let y := i.base c
  let N := (Scheme.Modules.pullback i).obj P.associatedModuleSheaf
  letI : Nonempty W.1 := ⟨⟨i.base η, hηW⟩⟩
  letI : Nonempty (i ⁻¹ᵁ W.1) := ⟨⟨η, hηW⟩⟩
  obtain ⟨a, haUnit, haRat, hFrame⟩ :=
    P.pullbackAssociated_frame_relation_on_overlap i y₀ y W hW₀ hWy
  refine ⟨a, haUnit, haRat, ?_⟩
  have hframe₀ := P.pullbackAssociated_genericFrame_restrict i y₀ h₀
    W.1 hW₀ hηW
  have hframey := P.pullbackAssociated_localFrame_toGeneric i y c
    (P.mem_chart y) W.1 hWy hηW
  have hgermeq := congrArg
    (N.presheaf.germ (i ⁻¹ᵁ W.1) η hηW) hFrame
  rw [Scheme.Modules.germ_smul N hηW] at hgermeq
  have hunit (t : Γ(P.associatedModuleSheaf, W.1)) :
      pullbackSectionHom i P.associatedModuleSheaf W.1 (i ⁻¹ᵁ W.1) le_rfl t =
        Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackUnitSections
          i P.associatedModuleSheaf W.1 t := by
    change N.presheaf.map (homOfLE le_rfl).op
      (Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackUnitSections
        i P.associatedModuleSheaf W.1 t) = _
    simp
  rw [hunit, hunit] at hgermeq
  rw [hframe₀, hframey]
  -- Both names for pulling a section back to the full preimage are the unit
  -- of the same pullback-pushforward adjunction.
  change N.presheaf.germ (i ⁻¹ᵁ W.1) η hηW
      (Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackUnitSections
        i P.associatedModuleSheaf W.1
        (P.associatedChartSectionsEquivAll y₀ hW₀ 1)) = _
  convert hgermeq.symm using 1
  rw [Scheme.Hom.appLE_eq_app]

end Negativity
