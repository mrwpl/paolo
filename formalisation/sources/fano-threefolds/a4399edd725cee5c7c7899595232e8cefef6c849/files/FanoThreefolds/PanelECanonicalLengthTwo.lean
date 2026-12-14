import FanoThreefolds.PanelEIntegralCurveCanonical
import StacksFrontier.AlgebraicGeometry.Thickenings.SummandSubscheme
import StacksFrontier.AlgebraicGeometry.Conormal.FirstOrderThickening
import StacksFrontier.AlgebraicGeometry.TwistedSheaf.EmptySupport

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open TopologicalSpace Stacks.ModuleStalk

universe u
namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

@[instance_reducible] noncomputable local instance canonicalClusterMonoidal (C : Scheme.{u}) :
    MonoidalCategory C.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal C.sheaf.obj C.ringCatSheaf.property

/-- Twisting an ideal by an injection of line bundles increases its first
cohomology defect by at most the difference of the two degrees, in the
direction from the larger line bundle to the smaller one. -/
theorem idealTwist_firstCohomology_difference_le (S : CohenMacaulayCurveSituation.{u})
    (Z : S.X.IdealSheafData) (dZ : topologicalKrullDim Z.subscheme ≤ 0)
    (L M : S.X.Modules) [Stacks.Ample.IsInvertibleModule S.X L]
    [Stacks.Ample.IsInvertibleModule S.X M] (v : L ⟶ M) [Mono v] :
    (Module.finrank S.k (cohomologyOverField S.k S.f (S.idealTwist Z L) 1) : ℤ) -
        Module.finrank S.k (cohomologyOverField S.k S.f (S.idealTwist Z M) 1) ≤
      invertibleCurveDegree S.k S.f S.dimension_one.le M -
        invertibleCurveDegree S.k S.f S.dimension_one.le L := by
  let a : S.idealTwist Z L ⟶ S.idealTwist Z M := v ▷ S.idealSheafModule Z
  let i : S.idealSheafModule Z ⟶ 𝟙_ S.X.Modules := Stacks.IdealSheafSequence.divisorIdealMap Z
  have square : a ≫ S.idealTwistι Z M = S.idealTwistι Z L ≫ v := by
    change (v ▷ S.idealSheafModule Z) ≫ (M ◁ i) ≫ (ρ_ M).hom =
      ((L ◁ i) ≫ (ρ_ L).hom) ≫ v
    rw [← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc]
  letI : Mono a := mono_of_mono_fac square
  letI hL := fixedTest_idealTwistCoherent S L Z
  letI hM := fixedTest_idealTwistCoherent S M Z
  letI := finiteDimensional_cohomologyOverField_of_isProper S.k S.f (S.idealTwist Z M) 0
  have short := ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel a)
    (inferInstance : Mono a) (inferInstance : Epi (cokernel.π a))
  obtain ⟨_, inj, _, _, _⟩ := exists_cohomologyOverField_longExactSequence S.k S.f short
  have le := LinearMap.finrank_le_finrank_of_injective
    (f := (cohomologyOverFieldMap S.k S.f a 0).hom) inj
  change Module.finrank S.k (cohomologyOverField S.k S.f (S.idealTwist Z L) 0) ≤
    Module.finrank S.k (cohomologyOverField S.k S.f (S.idealTwist Z M) 0) at le
  have euler (N : S.X.Modules) [N.IsCoherent] := eulerCharacteristic_eq_sub_of_isZero
    S.k S.f N (isZero_cohomologyOverField_two_le S.k S.f S.dimension_one.le N)
  have dl := fixedTest_twistedIdealEuler S L Z dZ
  have dm := fixedTest_twistedIdealEuler S M Z dZ
  have el := euler (S.idealTwist Z L)
  have em := euler (S.idealTwist Z M)
  omega

private theorem zeroDimensionalCokernel_of_nonzero_mono_to_line
    (S : CohenMacaulayCurveSituation.{u}) [IsIntegral S.X] {E W : S.X.Modules}
    [Stacks.SheafOfModules.IsInvertible S.X.presheaf S.X.ringCatSheaf.2 W]
    [E.IsCoherent] [W.IsCoherent] (v : E ⟶ W) (nonzero : v ≠ 0) [Mono v] :
    topologicalKrullDim (_root_.SheafOfModules.supp (cokernel v)) ≤ 0 := by
  classical
  letI : IsLocallyNoetherian S.X := LocallyOfFiniteType.isLocallyNoetherian S.f
  letI : IsNoetherian S.X := isNoetherian_of_locallyOfFiniteType S.f
  letI : E.IsQuasicoherent := isQuasicoherent_of_isCoherent E
  have hQ := AlgebraicGeometry.isCoherent_cokernel_of_isCoherent
    (inferInstanceAs E.IsCoherent) (inferInstanceAs W.IsCoherent) v
  have mem : genericPoint S.X ∈ _root_.SheafOfModules.supp E := by
    by_contra absent
    exact nonzero ((isZero_of_mono_of_genericPoint_notMem v absent).eq_of_src v 0)
  obtain ⟨x, hx⟩ := mem
  have inj : Function.Injective (mapFun (v ≫ 𝟙 W) (genericPoint S.X)) :=
    TopCat.Presheaf.stalkFunctor_map_injective_of_app_injective
      (f := (v ≫ 𝟙 W).mapPresheaf)
      (fun U => Scheme.Modules.injective_app_of_mono (v ≫ 𝟙 W) U) (genericPoint S.X)
  have away := genericPoint_notMem_supp_cokernel_of_genericPoint_mem_supp v (𝟙 W)
    ⟨x, fun h => hx (inj (h.trans (map_zero _).symm))⟩
  exact topologicalKrullDim_supp_le_zero_of_genericPoint_notMem S.dimension_one.le _
    (@_root_.SheafOfModules.IsCoherent.isFiniteType _ _ _ _ hQ) away

set_option maxHeartbeats 800000 in
/-- If the canonical system fails on a length-two closed subscheme of an
integral Gorenstein curve, twisting by any effective point of degree one
produces a subsheaf of the dualizing sheaf with quotient of length one.
The test scheme can be nonreduced and supported at a singular point. -/
theorem canonicalLengthTwo_mono_afterPoint (S : CohenMacaulayCurveSituation.{u})
    [IsIntegral S.X] (Z : S.X.IdealSheafData) (dZ : topologicalKrullDim Z.subscheme ≤ 0)
    (two : S.subschemeDegree Z = 2) (L : S.X.Modules)
    [invL : Stacks.Ample.IsInvertibleModule S.X L]
    (canonical : L ≅ Stacks.Duality.dualizingSheafOverField S.f)
    (fail : ¬ Function.Surjective ((S.subschemeRestrictionπ Z L).val.app (op ⊤)))
    (T : S.X.Modules) [invT : Stacks.Ample.IsInvertibleModule S.X T]
    (one : invertibleCurveDegree S.k S.f S.dimension_one.le T = 1)
    (t : T.sections) (reg : IsRegularSection _ _ t) :
    ∃ v : S.idealTwist Z (L ⊗ T) ⟶ Stacks.Duality.dualizingSheafOverField S.f,
      v ≠ 0 ∧ Mono v ∧ topologicalKrullDim (_root_.SheafOfModules.supp (cokernel v)) ≤ 0 ∧
      ∃ hQ : (cokernel v).IsCoherent,
        @eulerCharacteristic S.k _ S.X S.f _ (cokernel v) hQ = 1 := by
  classical
  let M : S.X.Modules := L ⊗ T
  let W := Stacks.Duality.dualizingSheafOverField S.f
  letI hL : Stacks.SheafOfModules.IsInvertible S.X.presheaf S.X.ringCatSheaf.2 L :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ invL
  letI hT : Stacks.SheafOfModules.IsInvertible S.X.presheaf S.X.ringCatSheaf.2 T :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ invT
  letI hW : Stacks.SheafOfModules.IsInvertible S.X.presheaf S.X.ringCatSheaf.2 W :=
    Stacks.SheafOfModules.isInvertible_of_iso _ _ canonical
  letI hM : Stacks.SheafOfModules.IsInvertible S.X.presheaf S.X.ringCatSheaf.2 M :=
    Stacks.SheafOfModules.isInvertible_tensorSheaf _ _ L T
  letI : Stacks.Ample.IsInvertibleModule S.X M := hM.toAlgebraicGeometry
  letI : Stacks.Ample.IsInvertibleModule S.X W := hW.toAlgebraicGeometry
  letI : M.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible S.k S.f M
  letI : W.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible S.k S.f W
  letI : L.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible S.k S.f L
  letI : (S.idealTwist Z M).IsCoherent := fixedTest_idealTwistCoherent S M Z
  let m : L ⟶ M := (ρ_ L).inv ≫ L ◁ T.unitHomEquiv.symm t
  obtain ⟨_, short⟩ := shortExact_zeroScheme_twist_of_isRegularSection S.X T t reg L
  letI : Mono m := short.mono_f
  have degree : invertibleCurveDegree S.k S.f S.dimension_one.le M =
      invertibleCurveDegree S.k S.f S.dimension_one.le L + 1 :=
    (invertibleCurveDegree_tensorSheaf_eq_add S.k S.f S.dimension_one.le L T).trans
      (congrArg (fun e : ℤ => invertibleCurveDegree S.k S.f S.dimension_one.le L + e) one)
  have size := idealTwist_firstCohomology_difference_le S Z dZ L M m
  have hl := (finrank_cohomologyOverField_eq_of_iso S.k S.f canonical 1).trans
    S.finrank_cohomologyOverField_one_dualizingSheafOverField_eq_one
  have obstruction : ¬ IsZero (cohomologyOverField S.k S.f (S.idealTwist Z M) 1) := by
    intro trivial
    letI := ModuleCat.subsingleton_of_isZero trivial
    have zero : Module.finrank S.k (cohomologyOverField S.k S.f (S.idealTwist Z M) 1) = 0 :=
      Module.finrank_zero_of_subsingleton
    exact fail (anticanonicalCurve_restrictionSections_onto S L Z dZ (by omega) hl)
  obtain ⟨v, ne, mono⟩ := S.exists_mono_idealTwist_dualizingSheaf Z M obstruction
  letI : Mono v := mono
  have dimQ := zeroDimensionalCokernel_of_nonzero_mono_to_line S (W := W) v ne
  letI hQ : (cokernel v).IsCoherent := AlgebraicGeometry.isCoherent_cokernel_of_isCoherent
    (inferInstanceAs (S.idealTwist Z M).IsCoherent) (inferInstanceAs W.IsCoherent) v
  refine ⟨v, ne, mono, dimQ, hQ, ?_⟩
  have seq := ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel v) mono
    (inferInstance : Epi (cokernel.π v))
  have add := @eulerCharacteristic_add_of_shortExact S.k _ S.X S.f _ _ seq
    (inferInstanceAs (S.idealTwist Z M).IsCoherent) (inferInstanceAs W.IsCoherent) hQ
  change eulerCharacteristic S.k S.f W =
    eulerCharacteristic S.k S.f (S.idealTwist Z M) + eulerCharacteristic S.k S.f (cokernel v) at add
  letI := S.isCoherent_unit_ringedSpace
  have degL := invertibleCurveDegree_eq_eulerCharacteristic_sub S.k S.f S.dimension_one.le L
  have chiO := eulerCharacteristic_unit_eq_one_sub_genus S.k S.f S.dimension_one.le
  have chiW : eulerCharacteristic S.k S.f L = eulerCharacteristic S.k S.f W :=
    eulerCharacteristic_eq_of_iso S.k S.f canonical
  have chiE := fixedTest_twistedIdealEuler S M Z dZ
  omega

end FanoThreefolds.PanelE
end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf)

universe u
namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

@[instance_reducible] noncomputable local instance movingCanonicalTestMonoidal (C : Scheme.{u}) :
    MonoidalCategory C.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal C.sheaf.obj C.ringCatSheaf.property

private theorem idealTwist_h1_le_of_surjective (S : CohenMacaulayCurveSituation.{u})
    (L : S.X.Modules) [Stacks.Ample.IsInvertibleModule S.X L] (Y : S.X.IdealSheafData)
    (sep : Function.Surjective ((S.subschemeRestrictionπ Y L).val.app (op ⊤))) :
    Module.finrank S.k (cohomologyOverField S.k S.f (S.idealTwist Y L) 1) ≤
      Module.finrank S.k (cohomologyOverField S.k S.f L 1) := by
  letI : L.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible S.k S.f L
  letI := finiteDimensional_cohomologyOverField_of_isProper S.k S.f L 1
  let p := S.subschemeRestrictionπ Y L
  have onto : Function.Surjective (cohomologyOverFieldMap S.k S.f p 0).hom := by
    intro y
    obtain ⟨x, hx⟩ := sep (cohomologyOverFieldZeroEquivSections S.k S.f _ y)
    let a := (cohomologyOverFieldZeroEquivSections S.k S.f L).symm x
    refine ⟨a, (cohomologyOverFieldZeroEquivSections S.k S.f _).injective ?_⟩
    rw [cohomologyOverFieldZeroEquivSections_cohomologyOverFieldMap]
    have forget : p.app ⊤ x = ((S.subschemeRestrictionπ Y L).val.app (op ⊤)) x := rfl
    exact (congrArg (p.app ⊤) ((cohomologyOverFieldZeroEquivSections S.k S.f L).apply_symm_apply x)).trans
      (forget.trans hx)
  obtain ⟨δ, _, _, bc, ca⟩ := exists_cohomologyOverField_longExactSequence S.k S.f
    (S.shortExact_idealTwistι_subschemeRestrictionπ Y L)
  let α := (cohomologyOverFieldMap S.k S.f (S.idealTwistι Y L) 1).hom
  apply LinearMap.finrank_le_finrank_of_injective (f := α)
  intro x y same
  apply sub_eq_zero.mp
  obtain ⟨z, hz⟩ := (ca 0 (x-y)).mp
    (show α (x-y) = 0 by rw [map_sub, same, sub_self])
  exact hz.symm.trans ((bc 0 z).mpr (onto z))

/-- An isomorphism of ideals preserves the degree of a length-two cluster
on an integral curve. In particular its second scheme is actually finite. -/
private theorem lengthTwo_of_idealIso (S : CohenMacaulayCurveSituation.{u}) [IsIntegral S.X]
    {Z Y : S.X.IdealSheafData} (small : topologicalKrullDim Z.subscheme ≤ 0)
    (two : S.subschemeDegree Z = 2) (e : S.idealSheafModule Z ≅ S.idealSheafModule Y) :
    topologicalKrullDim Y.subscheme ≤ 0 ∧ S.subschemeDegree Y = 2 := by
  classical
  letI := S.isCoherent_idealSheafModule Z
  letI := S.isCoherent_idealSheafModule Y
  have χZ := S.eulerCharacteristic_idealSheafModule Z small
  have χe := eulerCharacteristic_eq_of_iso S.k S.f e
  have properSupport : (Y.support : Set S.X) ≠ Set.univ := by
    intro whole
    letI : IsIso Y.subschemeι := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr
      ((Scheme.IdealSheafData.ker_subschemeι Y).trans
        (Scheme.IdealSheafData.support_eq_top_iff.mp (Closeds.coe_eq_univ.mp whole)))
    have zero := Stacks.Conormal.isZero_idealSheaf_of_isIso Y.subschemeι
    have χzero := eulerCharacteristic_eq_zero_of_isZero S.k S.f (S.idealSheafModule Y)
      (S.isCoherent_idealSheafModule Y) zero
    omega
  have dY : topologicalKrullDim Y.subscheme ≤ 0 := by
    rw [← AlgebraicGeometry.topologicalKrullDim_support_eq Y]
    exact topologicalKrullDim_le_zero_of_isClosed_of_ne_univ S.dimension_one.le _
      Y.support.isClosed properSupport
  have χY := S.eulerCharacteristic_idealSheafModule Y dY
  exact ⟨dY, by omega⟩

set_option maxHeartbeats 800000 in
/-- Every length-two cluster that fails to impose two independent canonical
conditions moves to a length-two cluster containing any prescribed effective
Cartier point of degree one. The isomorphism of ideals is on the original
scheme, and the moved test again fails on its actual sections. -/
theorem canonicalLengthTwo_moves_through_point (S : CohenMacaulayCurveSituation.{u})
    [IsIntegral S.X] (Z : S.X.IdealSheafData) (dZ : topologicalKrullDim Z.subscheme ≤ 0)
    (two : S.subschemeDegree Z = 2) (L : S.X.Modules)
    [invL : Stacks.Ample.IsInvertibleModule S.X L]
    (canonical : L ≅ Stacks.Duality.dualizingSheafOverField S.f)
    (fail : ¬ Function.Surjective ((S.subschemeRestrictionπ Z L).val.app (op ⊤)))
    (P : S.X.IdealSheafData) [IsEffectiveCartierDivisor P]
    (point : invertibleCurveDegree S.k S.f S.dimension_one.le (divisorSheaf P) = 1) :
    ∃ Y : S.X.IdealSheafData, Y ≤ P ∧ topologicalKrullDim Y.subscheme ≤ 0 ∧
      S.subschemeDegree Y = 2 ∧ Nonempty (S.idealSheafModule Z ≅ S.idealSheafModule Y) ∧
      ¬ Function.Surjective ((S.subschemeRestrictionπ Y L).val.app (op ⊤)) := by
  classical
  let T := divisorSheaf P
  let A : S.X.Modules := L ⊗ T
  let H := Scheme.Modules.tensorLeft A
  let I := S.idealSheafModule Z
  let J := S.idealSheafModule P
  letI hT : Stacks.Ample.IsInvertibleModule S.X T := Stacks.Divisors.isInvertible_divisorSheaf P
  letI sT := Stacks.Divisors.isTensorInvertible_invertibleSheaf P
  letI sJ := Stacks.Divisors.isTensorInvertible_negativeTwist P
  letI sL : Stacks.SheafOfModules.IsInvertible S.X.presheaf S.X.ringCatSheaf.2 L :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ invL
  let sA : Stacks.SheafOfModules.IsInvertible S.X.presheaf S.X.ringCatSheaf.2 A :=
    Stacks.SheafOfModules.isInvertible_tensorSheaf _ _ L T
  letI : H.IsEquivalence :=
    (Stacks.SheafOfModules.isInvertible_iff_tensorLeftFunctor_isEquivalence _ _ A).mp sA
  letI : I.IsCoherent := S.isCoherent_idealSheafModule Z
  letI : I.IsQuasicoherent := isQuasicoherent_of_isCoherent I
  let evalP : T ⊗ J ≅ 𝟙_ S.X.Modules := Stacks.SheafOfModules.Scheme.evaluationIso S.X J
  let cancel : H.obj J ≅ Stacks.Duality.dualizingSheafOverField S.f :=
    α_ L T J ≪≫ whiskerLeftIso L evalP ≪≫ ρ_ L ≪≫ canonical
  obtain ⟨v, _, hv, _, _⟩ := canonicalLengthTwo_mono_afterPoint S Z dZ two L canonical fail T
    point (Stacks.Divisors.canonicalSection' P) (Stacks.Divisors.canonicalSection_isRegular P)
  letI : Mono v := hv
  let lifted : I ⟶ J := H.preimage (v ≫ cancel.inv)
  letI : Mono lifted := H.mono_of_mono_map (by
    change Mono (H.map (H.preimage (v ≫ cancel.inv)))
    rw [H.map_preimage]
    infer_instance)
  let κ : I ⟶ SheafOfModules.unit S.X.ringCatSheaf := lifted ≫
    Stacks.IdealSheafSequence.divisorIdealMap P
  letI hκ : Mono κ := inferInstanceAs (Mono (lifted ≫ Stacks.IdealSheafSequence.divisorIdealMap P))
  let Y := Stacks.Thickenings.idealSheafDataOfMono (W := S.X) κ hκ
  have contain : Y ≤ P := by
    have h := Stacks.Thickenings.idealSheafDataOfMono_le_ker κ hκ P.subschemeι
      (by change (lifted ≫ kernel.ι _) ≫ Stacks.IdealSheafSequence.divisorQuotientMap P = 0
          rw [Category.assoc, kernel.condition, comp_zero])
    simpa only [Scheme.IdealSheafData.ker_subschemeι] using h
  let e : I ≅ S.idealSheafModule Y := Stacks.Thickenings.idealSheafIsoOfMono κ hκ
  obtain ⟨dY, nY⟩ := lengthTwo_of_idealIso S dZ two e
  refine ⟨Y, contain, dY, nY, ⟨e⟩, ?_⟩
  intro onto
  have h1 := (finrank_cohomologyOverField_eq_of_iso S.k S.f canonical 1).trans
    S.finrank_cohomologyOverField_one_dualizingSheafOverField_eq_one
  have bound := idealTwist_h1_le_of_surjective S L Y onto
  let eL : S.idealTwist Z L ≅ S.idealTwist Y L := (Scheme.Modules.tensorLeft L).mapIso e
  have dimensions := finrank_cohomologyOverField_eq_of_iso S.k S.f eL 1
  exact fail (anticanonicalCurve_restrictionSections_onto S L Z dZ (by omega) h1)

end FanoThreefolds.PanelE
end
