import StacksFrontier.AlgebraicGeometry.Blowup.PointBlowupHigherDirectImage
import StacksFrontier.AlgebraicGeometry.Blowup.StructureSheafPushforward
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.UFDExtension
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
import StacksFrontier.AlgebraicGeometry.Intersection.ProperIntersections.PreimageDimension
import StacksFrontier.AlgebraicGeometry.LeraySectionsCollapse.Leray
import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.CohomologyBridge

/-! Structure sheaf cohomology under blowing up a centre with locally
free conormal of rank two. Over every local ring we have a two-generator
ideal. The positive direct images vanish by flat base change. -/

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open Stacks.Cohomology.Basis Stacks.AlgebraicGeometry.TopDegreeBaseChange
open Stacks.Cohomology.AffineBase Stacks.AlgebraicGeometry.SchemeHigherDirectImage

universe u
namespace FanoThreefolds.PanelE.GenusBound.Line

attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Y C : Scheme.{u}}

private theorem two_generators {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    (size : I.spanFinrank ≤ 2) : ∃ a b : R, I = Ideal.span {a,b} := by
  classical
  obtain ⟨t,card,gen⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (IsNoetherian.noetherian I)
  change Ideal.span (t : Set R) = I at gen
  rcases (show t.card = 0 ∨ t.card = 1 ∨ t.card = 2 by omega) with zero | one | two
  · rw [Finset.card_eq_zero.mp zero] at gen
    exact ⟨0,0,by simpa using gen.symm⟩
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp one
    exact ⟨a,a,by simpa using gen.symm⟩
  · obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp two
    exact ⟨a,b,by simpa using gen.symm⟩

private theorem stalk_generators [IsLocallyNoetherian Y] (i : C ⟶ Y) [IsClosedImmersion i]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} (Stacks.Conormal.conormalSheaf i) 2]
    (y : Y) :
    ∃ a b : Y.presheaf.stalk y, IdealSheafData.stalk i.ker y = Ideal.span {a,b} := by
  by_cases hy : y ∈ (i.ker.support : Set Y)
  · have eq : (i.ker.support : Set Y) = Set.range i :=
      i.support_ker.trans i.isClosedEmbedding.isClosed_range.closure_eq
    rw [eq] at hy
    obtain ⟨z,rfl⟩ := hy
    rw [IdealSheafData.stalk_ker_of_isClosedImmersion i z]
    exact two_generators _ (spanFinrank_ker_stalkMap_le_of_conormal_rank i 2 z)
  · refine ⟨1,1,?_⟩
    rw [(IdealSheafData.stalk_eq_top_iff_not_mem_support i.ker y).2 hy]
    simp

private theorem local_vanishing (I : Y.IdealSheafData) (y : Y)
    (pair : ∃ a b : Y.presheaf.stalk y, IdealSheafData.stalk I y = Ideal.span {a,b})
    (q : ℕ) (hq : 0 < q) :
    let J := I.comap (Y.fromSpecStalk y)
    IsZero (Hgroup (blowUp J).ringCatSheaf ⊤ q (SheafOfModules.unit (blowUp J).ringCatSheaf)) := by
  obtain ⟨a,b,gen⟩ := pair
  let K := IdealSheafData.stalk I y
  change K = Ideal.span {a,b} at gen
  have ha : a ∈ K := by rw [gen]; exact Ideal.subset_span (Set.mem_insert a {b})
  have hb : b ∈ K := by rw [gen]; exact Ideal.subset_span (Set.mem_insert_of_mem a (Set.mem_singleton b))
  have sq : K^2 = Ideal.span {a,b} * K := by rw [← gen]; exact pow_two K
  have e : I.comap (Y.fromSpecStalk y) =
      Scheme.IdealSheafData.ofIdealTop (X := Spec (Y.presheaf.stalk y))
        (K.map (Scheme.ΓSpecIso (Y.presheaf.stalk y)).inv.hom) := by
    apply Scheme.IdealSheafData.ext_of_isAffine
    rw [ideal_comap_fromSpecStalk]
    simp [K]
  dsimp only
  rw [e]
  exact isZero_Hgroup_blowUp_maximalIdeal_of_sq_eq (Y.presheaf.stalk y) K ha hb sq q hq

private instance unit_qc (X : Scheme.{u}) :
    (SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent :=
  Stacks.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit _

set_option maxHeartbeats 500000 in
/-- The higher direct images of the structure sheaf for every locally
two-generated centre, without a regularity assumption on that centre. -/
theorem direct_image_zero [IsLocallyNoetherian Y] (I : Y.IdealSheafData)
    (pair : ∀ y : Y, ∃ a b : Y.presheaf.stalk y, IdealSheafData.stalk I y = Ideal.span {a,b})
    (q : ℕ) (hq : 0 < q) :
    IsZero (((Scheme.Modules.pushforward (blowUpToBase I)).rightDerivedPlus q).obj
      (SheafOfModules.unit (blowUp I).ringCatSheaf)) := by
  let g := blowUpToBase I
  let O := SheafOfModules.unit (blowUp I).ringCatSheaf
  let F := ((Scheme.Modules.pushforward g).rightDerivedPlus (q : ℤ)).obj O
  letI : F.IsQuasicoherent :=
    AlgebraicGeometry.ProperCoherentFiniteType.isQuasicoherent_rightDerivedPlus g O inferInstance q
  refine AlgebraicGeometry.isZero_of_forall_isZero_stalk F fun y => ?_
  let b := Y.fromSpecStalk y
  letI : Flat b := flat_fromSpecStalk Y y
  obtain ⟨h,hpb⟩ := exists_isPullback_blowUpToBase_comap b I
  let p := blowUpToBase (I.comap b)
  have loc := local_vanishing I y (pair y) q hq
  have hp : IsZero (((Scheme.Modules.pushforward p).rightDerivedPlus q).obj
      (SheafOfModules.unit (blowUp (I.comap b)).ringCatSheaf)) :=
    isZero_rightDerivedPlus_pushforward_of_isZero_cohomology p q _
      ((isZero_rightDerivedPlus_moduleGlobalSections_iff_isZero_Hgroup _ _ q).2 loc)
  have hpull : IsZero ((Scheme.Modules.pullback b).obj F) := by
    have h₁ : IsZero (((Scheme.Modules.pushforward p).rightDerivedPlus q).obj
        ((Scheme.Modules.pullback h).obj O)) :=
      hp.of_iso (((Scheme.Modules.pushforward p).rightDerivedPlus q).mapIso
        (Scheme.Modules.pullbackUnitIso h))
    exact h₁.of_iso (Stacks.AlgebraicGeometry.FlatBaseChangeDerived.higherBaseChangeIso hpb.flip O q)
  obtain ⟨_,⟨U,hU,rfl⟩,hyU,-⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  obtain ⟨e,-⟩ := exists_fromSpecStalkSectionsStalkLinearEquiv F y hU hyU
  letI : Subsingleton (Γ((Scheme.Modules.pullback b).obj F, ⊤)) :=
    ModuleCat.isZero_iff_subsingleton.mp ((SheafOfModules.evaluation _ (op ⊤)).map_isZero hpull)
  rw [AddCommGrpCat.isZero_iff_subsingleton]
  exact e.symm.toEquiv.subsingleton

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] Stacks.SchemeCohomology.sheafOfModules_abelian
  Stacks.Cohomology.enoughInjectives_sheafOfModules_ringCatSheaf

/-- Cohomology of the structure sheaf survives as an additive group in
every degree, over the original field. -/
theorem blowup_unit_vanishing [IsIntegral Y] [IsNormal Y] [IsNoetherian Y]
    {k : Type u} [Field k] (s : Y ⟶ Spec (.of k))
    (i : C ⟶ Y) [IsClosedImmersion i] (nz : i.ker ≠ ⊥)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} (Stacks.Conormal.conormalSheaf i) 2]
    (d : ℕ) (h : Subsingleton (cohomologyOverField k s (SheafOfModules.unit Y.ringCatSheaf) d)) :
    Subsingleton (cohomologyOverField k (blowUpToBase i.ker ≫ s)
      (SheafOfModules.unit (blowUp i.ker).ringCatSheaf) d) := by
  let f := blowUpToBase i.ker
  let M : (blowUp i.ker).Modules := SheafOfModules.unit (blowUp i.ker).ringCatSheaf
  let N : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let P := (Scheme.Modules.pushforward f).obj M
  let a : N ⟶ P := _root_.SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  letI : IsIso a := isIso_unitToPushforwardObjUnit_blowUpToBase_of_isNormal i.ker nz
  have hv : ∀ q : ℕ, 0 < q → IsZero (((Scheme.Modules.pushforward f).rightDerived q).obj M) :=
    fun q hq => (Stacks.DerivedIndexing.isZero_rightDerived_obj_iff _ q M).2
      (direct_image_zero i.ker (stalk_generators i) q hq)
  let e := Stacks.LeraySections.schemeCohomologyIsoOfVanishingHigherDirectImages f hv d
  have hn : IsZero (Hgroup Y.ringCatSheaf ⊤ d N) :=
    AddCommGrpCat.isZero_iff_subsingleton.mpr
      ((cohomologyOverFieldAddEquivHgroup k s N d).toEquiv.subsingleton_congr.mp h)
  have hp : IsZero (Hgroup Y.ringCatSheaf ⊤ d P) :=
    hn.of_iso ((Hfunctor Y.ringCatSheaf ⊤ d).mapIso (asIso a)).symm
  have hm : IsZero (Hgroup (blowUp i.ker).ringCatSheaf ⊤ d M) := hp.of_iso e
  exact (cohomologyOverFieldAddEquivHgroup k (f ≫ s) M d).toEquiv.subsingleton_congr.mpr
    (AddCommGrpCat.isZero_iff_subsingleton.mp hm)

end FanoThreefolds.PanelE.GenusBound.Line
