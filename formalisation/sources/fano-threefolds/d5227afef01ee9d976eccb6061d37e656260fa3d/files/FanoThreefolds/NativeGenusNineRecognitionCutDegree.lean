import FanoThreefolds.PanelGRegularCutNumerics
import FanoThreefolds.GenerationSectionCurves
import FanoThreefolds.IntrinsicFixedDivisors
import FanoThreefolds.DegreeOneRegularPairCartier

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.GenusNineRecognition.Slice

open PanelG.RegularCut

attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
  cutBaseInvertible cutTwistInvertible MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}} {N a : ℕ}

noncomputable abbrev Space (k : Type u) [Field k] (N : ℕ) :=
  AlgebraicGeometry.Proj (polyGrading k N)

noncomputable abbrev power (j : Z ⟶ Space k N) [IsClosedImmersion j]
    (d : ℕ) (hd : topologicalKrullDim Z ≤ d) :=
  intersectionNumber k (projToSpecCoeff k N) j d hd (fun _ => twistingSheaf (polyGrading k N) 1)

noncomputable def sumCut {m : ℕ} (I : (Space k N).IdealSheafData)
    (L : Fin m → polyGrading k N a) : (Space k N).IdealSheafData :=
  I ⊔ ⨆ i, equationIdeal (L i)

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
      exact zeroScheme_zero Z (cutTwist j (F.1 : ℤ))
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

end FanoThreefolds.PanelE.GenusNineRecognition.Slice
