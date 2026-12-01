import Negativity.Projectivity
import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.RegularSectionExistence
import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.PoleLocus
import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.SectionRatio

/-! A regular meromorphic section of an invertible sheaf has a nonzero
rational local equation for its Weil divisor on each trivializing open. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace Negativity

universe u

theorem stacksMeromorphicDivisor_exists_local_equation
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (L : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property L]
    (s : MeromorphicSection Y.sheaf L)
    (hs : IsRegularMeromorphicSection Y.sheaf L s)
    (x : Y) :
    ∃ W : Y.Opens, x ∈ W ∧ ∃ a : Y.functionField, a ≠ 0 ∧
      ∀ Z : PrimeDivisor Y, Z.genericPoint ∈ W →
        (weilDivisorOfMeromorphicSection Y L s hs).val Z =
          Y.ord a Z.genericPoint := by
  classical
  have hqc : L.IsQuasicoherent := isQuasicoherent_of_isInvertible L
  have hL : AlgebraicGeometry.SheafOfModules.IsInvertible Y.presheaf
      Y.ringCatSheaf.2 L := ‹_›
  letI : Stacks.SheafOfModules.IsInvertible Y.presheaf
      (structureSheafRing Y.toRingedSpace).property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 hL
  obtain ⟨W, hxW, t, ht⟩ :=
    Stacks.SheafOfModules.exists_bijective_smul_of_isInvertible
      (X := Y.toRingedSpace) L x
  have hηW : genericPoint Y ∈ W :=
    ((genericPoint_spec Y).mem_open_set_iff W.isOpen).mpr ⟨x, trivial, hxW⟩
  have hspan := span_germ_eq_top_of_surjective_smul Y L W t
    fun V hV => (ht V hV).surjective
  obtain ⟨v, hv, -⟩ := exists_unique_eq_constantGenericStalkModuleSection Y L
    ((meromorphicSectionSheafIsoConstant Y L).val.hom.val.app (op (⊤ : Y.Opens))
      (s.val (op ⊤)))
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
    (Submodule.eq_top_iff'.1 (hspan (genericPoint Y) hηW) v)
  have hv0 : v ≠ 0 :=
    ne_zero_of_isRegularMeromorphicSection L s hs hv
  have ha0 : a ≠ 0 := by
    intro h0
    apply hv0
    rw [← ha, h0, zero_smul]
    rfl
  refine ⟨W, hxW, a, ha0, ?_⟩
  intro Z hZW
  have hgerm :
      (L.presheaf.stalkSpecializes ((genericPoint_spec Y).specializes trivial))
          (L.presheaf.germ W Z.genericPoint hZW t) =
        L.presheaf.germ W (genericPoint Y) hηW t :=
    TopCat.Presheaf.germ_stalkSpecializes_apply ..
  change orderOfVanishingMeromorphic Y L s hs Z = Y.ord a Z.genericPoint
  refine (orderOfVanishingMeromorphicData Y L s hs Z).2.2
    (L.presheaf.germ W Z.genericPoint hZW t) (hspan _ hZW) a ?_
  exact hv.trans (congrArg (constantGenericStalkModuleSection Y L ⊤)
    (by rw [hgerm]; exact ha.symm))

/-- Every invertible module on an integral locally Noetherian scheme has a
regular meromorphic section whose Weil divisor is locally given by a nonzero
rational function. -/
theorem stacksInvertible_exists_locallyCartierWeilDivisor
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (L : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property L] :
    ∃ (s : MeromorphicSection Y.sheaf L)
      (hs : IsRegularMeromorphicSection Y.sheaf L s),
      ∀ x : Y, ∃ W : Y.Opens, x ∈ W ∧
        ∃ a : Y.functionField, a ≠ 0 ∧
          ∀ Z : PrimeDivisor Y, Z.genericPoint ∈ W →
            (weilDivisorOfMeromorphicSection Y L s hs).val Z =
              Y.ord a Z.genericPoint := by
  obtain ⟨s, hs⟩ := exists_isRegularMeromorphicSection_of_isIntegral Y L
  exact ⟨s, hs, fun x => stacksMeromorphicDivisor_exists_local_equation L s hs x⟩

end Negativity
