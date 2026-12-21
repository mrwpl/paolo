import FanoThreefolds.PanelGRegularCutNumerics
import FanoThreefolds.GenerationSectionCurves
import FanoThreefolds.IntrinsicFixedDivisors
import FanoThreefolds.NativeGenusTenRecognitionDegreeComponent
import FanoThreefolds.NativeGenusBoundLinearCurve

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.GenusTenRecognition.Slice

open PanelG.RegularCut

attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
  cutBaseInvertible cutTwistInvertible MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}} {N a : ℕ}

noncomputable abbrev Space (k : Type u) [Field k] (N : ℕ) :=
  AlgebraicGeometry.Proj (polyGrading k N)

noncomputable abbrev power (j : Z ⟶ Space k N) [IsClosedImmersion j]
    (d : ℕ) (hd : topologicalKrullDim Z ≤ d) :=
  intersectionNumber k (projToSpecCoeff k N) j d hd (fun _ => twistingSheaf (polyGrading k N) 1)

noncomputable abbrev stepIdeal (j : Z ⟶ Space k N) (l : polyGrading k N a) :=
  cutIdeal j ⟨a,l⟩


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

theorem same_power (i : X ⟶ Space k N) [IsClosedImmersion i]
    (j : Z ⟶ Space k N) [IsClosedImmersion j] (eq : j.ker = i.ker)
    {d : ℕ} (dim : topologicalKrullDim X = (d : WithBot ℕ∞))
    {m : ℕ} (hd : topologicalKrullDim Z = (m : WithBot ℕ∞)) :
    m = d ∧ power j m hd.le = power i d dim.le := by
  let f := IsClosedImmersion.lift j i eq.le
  letI : IsIso f := IsClosedImmersion.isIso_lift j i eq
  let e := asIso f
  have tr : e.hom ≫ j = i := IsClosedImmersion.lift_fac j i eq.le
  have h : topologicalKrullDim X = topologicalKrullDim Z :=
    IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso e).isHomeomorph
  have md : m = d := by exact_mod_cast hd.symm.trans (h.symm.trans dim)
  subst m
  exact ⟨rfl,(PanelG.RegularCut.intersectionNumber_of_iso_over
    (projToSpecCoeff k N) j e i tr d hd.le dim.le _).symm⟩

theorem step_kernel (j : Z ⟶ Space k N) [IsClosedImmersion j] (l : polyGrading k N a) :
    ((stepIdeal j l).subschemeι ≫ j).ker = j.ker ⊔ equationIdeal l :=
  cutIdeal_comp_ker j ⟨a,l⟩

set_option maxHeartbeats 1700000 in
/-- A proper single equation cuts a pure scheme and multiplies its degree by
the degree of the form. No smoothness of the intervening scheme is needed. -/
theorem cut_degree (j : Z ⟶ Space k N) [IsClosedImmersion j] [IsIntegral Z]
    (l : polyGrading k N a) {d : ℕ} (h : topologicalKrullDim Z = ((d+1 : ℕ) : WithBot ℕ∞))
    [Nonempty (stepIdeal j l).subscheme] (proper : ¬ equationIdeal l ≤ j.ker) :
    let D := stepIdeal j l
    ∃ hd : topologicalKrullDim D.subscheme = (d : WithBot ℕ∞),
      (∀ C : irreducibleComponents D.subscheme, topologicalKrullDim C.val = (d : WithBot ℕ∞)) ∧
      (IsCohenMacaulay Z → IsCohenMacaulay D.subscheme) ∧
      power (D.subschemeι ≫ j) d hd.le = (a : ℤ) * power j (d+1) h.le := by
  intro D
  let f := j ≫ projToSpecCoeff k N
  letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian f
  let F : Form k N := ⟨a,l⟩
  letI : SheafOfModules.IsInvertible Z.sheaf.obj Z.ringCatSheaf.property (cutTwist j (F.1 : ℤ)) :=
    cutTwistInvertible j (F.1 : ℤ)
  have reg : IsRegularSection _ _ (cutSection j F) := by
    apply isRegularSection_of_eval_top_ne_zero
    intro zero
    have bot : D = ⊥ := by
      change zeroScheme Z (cutTwist j (F.1 : ℤ)) ((cutSection j F).eval (op ⊤)) = ⊥
      rw [zero]
      exact AlgebraicGeometry.zeroScheme_zero (X := Z) (cutTwist j (F.1 : ℤ))
    letI : IsIso D.subschemeι := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr
      ((Scheme.IdealSheafData.ker_subschemeι D).trans bot)
    have eq : j.ker ⊔ equationIdeal l = j.ker :=
      (step_kernel j l).symm.trans (Scheme.Hom.ker_comp_of_isIso D.subschemeι j)
    exact proper (le_sup_right.trans_eq eq)
  letI cart : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection Z (cutTwist j (F.1 : ℤ))
      (cutSection j F)).2 reg
  have hd := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k f D cart h
  refine ⟨hd,?_,cartierCutCohenMacaulay D cart,?_⟩
  · exact fixedCartier_componentDimension f d (fun y =>
      (topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k Z f y).symm.trans h)
      D cart
  · exact (projectiveRegularCut_degree_step j F reg d h.le).choose_spec

theorem component_mass [IsIntegral X] (i : X ⟶ Space k N) [IsClosedImmersion i]
    (j : Z ⟶ Space k N) [IsClosedImmersion j]
    {d : ℕ} (dz : topologicalKrullDim Z = (d : WithBot ℕ∞))
    (pure : ∀ C : irreducibleComponents Z, topologicalKrullDim C.val = (d : WithBot ℕ∞))
    (le : j.ker ≤ i.ker) :
    ∃ (P : (Space k N).IdealSheafData) (dp : topologicalKrullDim P.subscheme = (d : WithBot ℕ∞)),
      IsIntegral P.subscheme ∧ j.ker ≤ P.subschemeι.ker ∧ P.subschemeι.ker ≤ i.ker ∧
      power P.subschemeι d dp.le ≤ power j d dz.le ∧
      (IsCohenMacaulay Z → power j d dz.le ≤ power P.subschemeι d dp.le → IsIntegral Z) := by
  let a := IsClosedImmersion.lift j i le
  have tr : a ≫ j = i := IsClosedImmersion.lift_fac j i le
  have amp := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2
    (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k N)
  obtain ⟨P,dp,intP,hit,inc,deg,rig⟩ := degree_component (projToSpecCoeff k N) j
    (a (genericPoint X)) d dz pure (twistingSheaf (polyGrading k N) 1) amp
  letI := intP
  refine ⟨P,dp,intP,le_ker_of_range _ _ ?_,?_,deg,rig⟩
  · rw [P.range_subschemeι]
    exact inc.trans j.range_subset_ker_support
  · rw [P.ker_subschemeι]
    apply le_ker_of_generic
    rw [← tr]
    exact hit

private theorem equal_ideal_three (i : X ⟶ Space k N) [IsClosedImmersion i]
    (j : Z ⟶ Space k N) [IsClosedImmersion j] [IsIntegral Z]
    (dx : topologicalKrullDim X = 3) (dz : topologicalKrullDim Z = 3)
    (le : j.ker ≤ i.ker) : j.ker = i.ker := by
  let f := IsClosedImmersion.lift j i le
  have tr : f ≫ j = i := IsClosedImmersion.lift_fac j i le
  letI : IsClosedImmersion (f ≫ j) := tr.symm ▸ (inferInstance : IsClosedImmersion i)
  letI : IsClosedImmersion f := IsClosedImmersion.of_comp_isClosedImmersion f j
  have all : Set.range f.base = Set.univ := by
    by_contra h
    have lt := topologicalKrullDim_lt_of_isClosed_ne_univ f.isClosedEmbedding.isClosed_range h
      (by rw [dz]; exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top 3))
    rw [topologicalKrullDim_range_eq f,dx,dz] at lt
    exact lt_irrefl _ lt
  letI : Surjective f := ⟨Set.range_eq_univ.mp all⟩
  letI : IsIso f := isIso_of_isClosedImmersion_of_surjective f
  exact (Scheme.Hom.ker_comp_of_isIso f j).symm.trans (congrArg Scheme.Hom.ker tr)

/-- Equality of degree retains the full scheme structure of a pure
Cohen–Macaulay threefold containing the original integral threefold. -/
theorem degree_rigidity [IsIntegral X] (i : X ⟶ Space k N) [IsClosedImmersion i]
    (j : Z ⟶ Space k N) [IsClosedImmersion j]
    (dx : topologicalKrullDim X = 3) (dz : topologicalKrullDim Z = 3)
    (pure : ∀ C : irreducibleComponents Z, topologicalKrullDim C.val = 3)
    (cm : IsCohenMacaulay Z) (le : j.ker ≤ i.ker)
    (mass : power j 3 dz.le ≤ power i 3 dx.le) : j.ker = i.ker := by
  obtain ⟨P,dp,ip,_,inc,_,rig⟩ := component_mass i j (d := 3) dz pure le
  letI := ip
  have eq := equal_ideal_three i P.subschemeι dx dp inc
  have deg := (same_power i P.subschemeι eq (d := 3) (m := 3) dx dp).2
  letI := rig cm (mass.trans_eq deg.symm)
  exact equal_ideal_three i j dx dz le

end FanoThreefolds.PanelE.GenusTenRecognition.Slice
