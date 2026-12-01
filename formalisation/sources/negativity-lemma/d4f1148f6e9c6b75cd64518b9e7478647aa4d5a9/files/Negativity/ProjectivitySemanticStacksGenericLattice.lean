import Negativity.RegularRationalSection

/-! Every rational function represents a local section of a Cartier fractional-ideal
sheaf near the generic point. This is the surjectivity input for identifying
its generic stalk with the function field. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem CartierPresentation.exists_generic_local_section_of_rational_below
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (U : Y.Opens) (hηU : genericPoint Y ∈ U) (v : Y.functionField) :
    ∃ V : Y.Opens, ∃ hVU : V ≤ U, ∃ hηV : genericPoint Y ∈ V,
      letI : Nonempty V := ⟨⟨genericPoint Y, hηV⟩⟩
      meromorphicSectionOfValue Y V v ∈ P.meromorphicSectionsSubmodule V := by
  let η := genericPoint Y
  have hreg : v * P.equation η ∈ stalkRegularSubring Y η := by
    refine ⟨v * P.equation η, ?_⟩
    change (Y.presheaf.stalkSpecializes
      ((genericPoint_spec Y).specializes trivial)).hom _ = _
    have hself : Y.presheaf.stalkSpecializes
        ((genericPoint_spec Y).specializes trivial) = 𝟙 _ := by
      exact Y.presheaf.stalkSpecializes_refl η
    rw [hself]
    rfl
  obtain ⟨V, hV, hηV, a, ha⟩ :=
    exists_local_regular_representative Y hreg (U ⊓ P.chart η)
      (Opens.mem_inf.mpr ⟨hηU, P.mem_chart η⟩)
  refine ⟨V, hV.trans inf_le_left, hηV, ?_⟩
  haveI : Nonempty V := ⟨⟨η, hηV⟩⟩
  intro z hz
  change meromorphicSectionValue Y V (meromorphicSectionOfValue Y V v) *
    P.equation z ∈ stalkRegularSubring Y z
  rw [meromorphicSectionValue_ofValue]
  apply (P.regular_mul_equation_iff z η (hV.trans inf_le_right hz) v).2
  refine ⟨Y.presheaf.germ V z hz a, ?_⟩
  rw [Y.algebraMap_germ_eq_germToFunctionField hz]
  exact ha

theorem CartierPresentation.exists_generic_local_section_of_rational
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (v : Y.functionField) :
    ∃ V : Y.Opens, ∃ hηV : genericPoint Y ∈ V,
      letI : Nonempty V := ⟨⟨genericPoint Y, hηV⟩⟩
      meromorphicSectionOfValue Y V v ∈ P.meromorphicSectionsSubmodule V := by
  obtain ⟨V, -, hηV, hm⟩ :=
    P.exists_generic_local_section_of_rational_below ⊤ (Set.mem_univ _) v
  exact ⟨V, hηV, hm⟩

end Negativity
