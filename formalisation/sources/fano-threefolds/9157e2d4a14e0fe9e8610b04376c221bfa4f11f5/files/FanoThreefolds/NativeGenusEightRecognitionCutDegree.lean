import FanoThreefolds.APIGenusEightConstructionUnit45
import FanoThreefolds.DegreeOneRegularPairCartier

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.GenusEightRecognition.Slice

open API20261208.GenusEight API20261208.GenusEight.Frame

attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
  ambientInv polInv MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}}

theorem le_ker_of_range [IsReduced X] (i : X ⟶ Y) [IsClosedImmersion i]
    (I : Y.IdealSheafData) (inc : Set.range i ⊆ (I.support : Set Y)) : I ≤ i.ker := by
  refine (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp (Closeds.closure_le.mpr inc)).trans ?_
  simpa only [Scheme.IdealSheafData.vanishingIdeal_top,Scheme.nilradical_eq_bot,
    Scheme.IdealSheafData.map_bot,Closeds.coe_top,Set.image_univ] using
    (Scheme.IdealSheafData.map_vanishingIdeal i (⊤ : Closeds X)).symm.le

theorem le_ker_of_generic [IsIntegral X] (i : X ⟶ Y) [IsClosedImmersion i]
    (I : Y.IdealSheafData) (hit : i (genericPoint X) ∈ I.support) : I ≤ i.ker := by
  apply le_ker_of_range i
  rintro _ ⟨x,rfl⟩
  exact ((genericPoint_specializes x).map i.continuous).mem_closed I.support.isClosed hit

theorem same_power (i : X ⟶ Plane k) [IsClosedImmersion i]
    (j : Z ⟶ Plane k) [IsClosedImmersion j] (eq : j.ker = i.ker)
    {d : ℕ} (dim : topologicalKrullDim X = (d : WithBot ℕ∞))
    {m : ℕ} (hd : topologicalKrullDim Z = (m : WithBot ℕ∞)) :
    m = d ∧ power j m hd.le = power i d dim.le := by
  let e := sameImageIso i j eq
  have tr : e.hom ≫ j = i := sameImageIso_fac i j _
  have h : topologicalKrullDim X = topologicalKrullDim Z :=
    IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso e).isHomeomorph
  have md : m = d := by exact_mod_cast hd.symm.trans (h.symm.trans dim)
  subst m
  exact ⟨rfl,(PanelG.RegularCut.intersectionNumber_of_iso_over
    (projToSpecCoeff k 14) j e i tr d hd.le dim.le _).symm⟩

theorem step_kernel (j : Z ⟶ Plane k) [IsClosedImmersion j] (l : Lin k) :
    ((stepIdeal j l).subschemeι ≫ j).ker = j.ker ⊔ rowIdeal l := by
  rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.ker_subschemeι]
  unfold stepIdeal
  rw [Stacks.IdealSheaf.map_comap_of_isClosedImmersion,sup_comm]

set_option maxHeartbeats 500000 in
/-- A proper hyperplane step is pure and degree preserving, without a
smoothness assumption on the intersection or on the ambient integral variety. -/
theorem cut_degree (j : Z ⟶ Plane k) [IsClosedImmersion j] [IsIntegral Z]
    (l : Lin k) {d : ℕ} (h : topologicalKrullDim Z = ((d+1 : ℕ) : WithBot ℕ∞))
    [Nonempty (stepIdeal j l).subscheme] (proper : ¬ rowIdeal l ≤ j.ker) :
    let D := stepIdeal j l
    ∃ hd : topologicalKrullDim D.subscheme = (d : WithBot ℕ∞),
      (∀ C : irreducibleComponents D.subscheme, topologicalKrullDim C.val = (d : WithBot ℕ∞)) ∧
      (IsCohenMacaulay Z → IsCohenMacaulay D.subscheme) ∧
      power (D.subschemeι ≫ j) d hd.le = power j (d+1) h.le := by
  intro D
  let f := j ≫ projToSpecCoeff k 14
  letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian f
  letI : SheafOfModules.IsInvertible Z.sheaf.obj Z.ringCatSheaf.property (pol j 1) := polInv j 1
  have reg : IsRegularSection _ _ (stepSection j l) := by
    apply isRegularSection_of_eval_top_ne_zero
    intro zero
    have bot : D = ⊥ := by
      rw [show D = _ from (stepSection_cut j l).symm,zero]
      exact zeroScheme_zero Z (pol j 1)
    letI : IsIso D.subschemeι := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr
      ((Scheme.IdealSheafData.ker_subschemeι D).trans bot)
    have eq : j.ker ⊔ rowIdeal l = j.ker :=
      (step_kernel j l).symm.trans (Scheme.Hom.ker_comp_of_isIso D.subschemeι j)
    exact proper (le_sup_right.trans_eq eq)
  letI cart : Stacks.Divisors.IsEffectiveCartierDivisor D := by
    rw [show D = _ from (stepSection_cut j l).symm]
    exact (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection _ _ _).2 reg
  have hd := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k f D cart h
  refine ⟨hd,?_,cartierCutCohenMacaulay D cart,?_⟩
  · exact fixedCartier_componentDimension f d (fun y =>
      (topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k Z f y).symm.trans h)
      D cart
  · let e := invertibleSheafIsoZeroSchemeOfIsRegularSection (pol j 1) (stepSection j l) reg ≪≫
      eqToIso (congrArg Stacks.Divisors.divisorSheaf (stepSection_cut j l))
    exact (intersectionNumber_eq_of_isEffectiveCartierDivisor k (projToSpecCoeff k 14) j d h.le
      (fun _ => twistingSheaf (polyGrading k 14) 1) D hd.le e).symm

end FanoThreefolds.PanelE.GenusEightRecognition.Slice
