import Negativity.ProjectiveLine
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-! A one-dimensional normal Noetherian scheme has valuation local rings.
This is the local regularity dichotomy needed to extend a rational function
to a map into the two affine charts of the projective line. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace Negativity

universe u

theorem valuationRing_stalk_of_krullDim_one
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1) (x : C)
    [IsIntegrallyClosed (C.presheaf.stalk x)] :
    ValuationRing (C.presheaf.stalk x) := by
  have hco : coheight x ≤ 1 := by
    simpa [hC] using (coheight_le_krullDim x)
  letI : Ring.KrullDimLE 1 (C.presheaf.stalk x) :=
    krullDimLE_of_coheight_le hco
  apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
    (C.presheaf.stalk x)).out 4 2).mp
  constructor
  · infer_instance
  · intro P hP hprime
    exact IsLocalRing.eq_maximalIdeal
      ((Ring.krullDimLE_one_iff_of_isPrime_bot.mp inferInstance) P hP hprime)

/-- At every point of a normal Noetherian curve, a rational function or its
inverse is regular in the local ring. -/
theorem mem_stalkRegular_or_inv_of_krullDim_one
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1) (x : C)
    [IsIntegrallyClosed (C.presheaf.stalk x)]
    (f : C.functionField) :
    f ∈ stalkRegularSubring C x ∨ f⁻¹ ∈ stalkRegularSubring C x := by
  letI : ValuationRing (C.presheaf.stalk x) :=
    valuationRing_stalk_of_krullDim_one C hC x
  exact ValuationRing.isInteger_or_isInteger (C.presheaf.stalk x) f

/-- The open locus where a rational function is regular in every stalk. -/
def rationalRegularLocus
    (C : Scheme.{u}) [IsIntegral C] (f : C.functionField) : C.Opens := by
  refine ⟨{x : C | f ∈ stalkRegularSubring C x}, ?_⟩
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨V, _, hxV, a, ha⟩ :=
    exists_local_regular_representative C hx ⊤ (Set.mem_univ x)
  haveI : Nonempty V := ⟨⟨x, hxV⟩⟩
  refine ⟨(V : Set C), ?_, V.isOpen, hxV⟩
  intro y hy
  refine ⟨C.presheaf.germ V y hy a, ?_⟩
  exact (C.algebraMap_germ_eq_germToFunctionField hy a).trans ha

theorem genericPoint_mem_rationalRegularLocus
    (C : Scheme.{u}) [IsIntegral C] (f : C.functionField) :
    genericPoint C ∈ rationalRegularLocus C f := by
  change f ∈ stalkRegularSubring C (genericPoint C)
  refine ⟨f, ?_⟩
  change (C.presheaf.stalkSpecializes
    ((genericPoint_spec C).specializes trivial)).hom f = f
  rw [show ((genericPoint_spec C).specializes trivial) =
    specializes_refl (genericPoint C) from Subsingleton.elim _ _,
    C.presheaf.stalkSpecializes_refl]
  rfl

/-- The canonical regular section representing a rational function on its
maximal regular locus. -/
def rationalRegularSection
    (C : Scheme.{u}) [IsIntegral C] (f : C.functionField) :
    Γ(C, rationalRegularLocus C f) := by
  letI : Nonempty (rationalRegularLocus C f) :=
    ⟨⟨genericPoint C, genericPoint_mem_rationalRegularLocus C f⟩⟩
  exact Classical.choose (exists_section_of_stalkRegular C
    (rationalRegularLocus C f) f (by intro x hx; exact hx))

theorem rationalRegularSection_value
    (C : Scheme.{u}) [IsIntegral C] (f : C.functionField) :
    letI : Nonempty (rationalRegularLocus C f) :=
      ⟨⟨genericPoint C, genericPoint_mem_rationalRegularLocus C f⟩⟩
    C.germToFunctionField (rationalRegularLocus C f)
      (rationalRegularSection C f) = f := by
  letI : Nonempty (rationalRegularLocus C f) :=
    ⟨⟨genericPoint C, genericPoint_mem_rationalRegularLocus C f⟩⟩
  exact Classical.choose_spec (exists_section_of_stalkRegular C
    (rationalRegularLocus C f) f (by intro x hx; exact hx))

/-- Restricting a regular section to a nonempty smaller open does not change
its value in the function field. -/
theorem germToFunctionField_restrict
    (C : Scheme.{u}) [IsIntegral C]
    {U V : C.Opens} (hVU : V ≤ U) [Nonempty V]
    (a : Γ(C, U)) :
    letI : Nonempty U := ⟨⟨(Classical.choice (inferInstance : Nonempty V)).1,
      hVU (Classical.choice (inferInstance : Nonempty V)).2⟩⟩
    C.germToFunctionField V (C.presheaf.map (homOfLE hVU).op a) =
      C.germToFunctionField U a := by
  letI : Nonempty U := ⟨⟨(Classical.choice (inferInstance : Nonempty V)).1,
      hVU (Classical.choice (inferInstance : Nonempty V)).2⟩⟩
  exact C.presheaf.germ_res_apply (homOfLE hVU) (genericPoint C)
    (((genericPoint_spec C).mem_open_set_iff V.isOpen).mpr
      (by simpa using (inferInstance : Nonempty V))) a

/-- The two regular representatives of `f` and `f⁻¹` are inverse units on
their common domain. This is the transition identity for the two charts of
the projective line, including points where one representative vanishes. -/
theorem rationalRegularSection_mul_inv_on_overlap
    (C : Scheme.{u}) [IsIntegral C] (f : C.functionField) (hf : f ≠ 0) :
    let U := rationalRegularLocus C f
    let V := rationalRegularLocus C f⁻¹
    let W := U ⊓ V
    C.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op
        (rationalRegularSection C f) *
      C.presheaf.map (homOfLE (inf_le_right : W ≤ V)).op
        (rationalRegularSection C f⁻¹) = 1 := by
  let U := rationalRegularLocus C f
  let V := rationalRegularLocus C f⁻¹
  let W := U ⊓ V
  have hηU := genericPoint_mem_rationalRegularLocus C f
  have hηV := genericPoint_mem_rationalRegularLocus C f⁻¹
  letI : Nonempty W := ⟨⟨genericPoint C, Opens.mem_inf.mpr ⟨hηU, hηV⟩⟩⟩
  apply C.germToFunctionField_injective W
  rw [map_mul, map_one]
  rw [germToFunctionField_restrict C (inf_le_left : W ≤ U),
    germToFunctionField_restrict C (inf_le_right : W ≤ V)]
  rw [rationalRegularSection_value C f,
    rationalRegularSection_value C f⁻¹]
  exact mul_inv_cancel₀ hf

/-- On a normal Noetherian curve, the regular loci of `f` and `f⁻¹`
cover the whole curve. -/
theorem rationalRegularLocus_sup_inv_eq_top
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (f : C.functionField) :
    rationalRegularLocus C f ⊔ rationalRegularLocus C f⁻¹ = ⊤ := by
  ext x
  letI : IsIntegrallyClosed (C.presheaf.stalk x) := hnormal x
  have hx := mem_stalkRegular_or_inv_of_krullDim_one C hC x f
  simpa [rationalRegularLocus] using hx

/-- A rational function is globally regular precisely when its regularity
locus is the whole scheme. -/
theorem rationalRegularLocus_eq_top_iff_global
    (C : Scheme.{u}) [IsIntegral C] [Nonempty (⊤ : C.Opens)]
    (f : C.functionField) :
    rationalRegularLocus C f = ⊤ ↔
      ∃ a : Γ(C, ⊤), C.germToFunctionField ⊤ a = f := by
  letI : Nonempty (⊤ : C.Opens) := ⟨⟨genericPoint C, trivial⟩⟩
  constructor
  · intro htop
    apply exists_section_of_stalkRegular C ⊤ f
    intro x _
    have hx : x ∈ rationalRegularLocus C f := by rw [htop]; trivial
    exact hx
  · rintro ⟨a, ha⟩
    apply le_antisymm le_top
    intro x _
    change f ∈ stalkRegularSubring C x
    refine ⟨C.presheaf.germ ⊤ x trivial a, ?_⟩
    exact (C.algebraMap_germ_eq_germToFunctionField (U := ⊤) trivial a).trans ha

/-- The pole set of a non-global rational function on a Noetherian integral
curve is a nonempty finite closed set. -/
theorem finite_nonempty_pole_set
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    [Nonempty (⊤ : C.Opens)]
    (hC : Order.krullDim C = 1) (f : C.functionField)
    (hglobal : ¬ ∃ a : Γ(C, ⊤), C.germToFunctionField ⊤ a = f) :
    (rationalRegularLocus C f : Set C)ᶜ.Finite ∧
      (rationalRegularLocus C f : Set C)ᶜ.Nonempty := by
  have hne : rationalRegularLocus C f ≠ ⊤ := by
    intro h; exact hglobal ((rationalRegularLocus_eq_top_iff_global C f).mp h)
  have hneSet : (rationalRegularLocus C f : Set C)ᶜ ≠ Set.univ := by
    intro hall
    have hη := genericPoint_mem_rationalRegularLocus C f
    have : genericPoint C ∈ (rationalRegularLocus C f : Set C)ᶜ :=
      hall ▸ Set.mem_univ _
    exact this hη
  constructor
  · exact finite_closed_subset_of_krullDim_one C hC _
      (rationalRegularLocus C f).isOpen.isClosed_compl hneSet
  · by_contra hempty
    have heq : rationalRegularLocus C f = ⊤ := by
      ext x
      have hx : x ∉ (rationalRegularLocus C f : Set C)ᶜ := by
        intro hx; exact hempty ⟨x, hx⟩
      simpa using hx
    exact hne heq

end Negativity
