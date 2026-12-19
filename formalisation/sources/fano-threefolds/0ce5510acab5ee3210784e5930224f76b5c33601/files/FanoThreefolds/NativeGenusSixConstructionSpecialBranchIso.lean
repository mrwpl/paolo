import FanoThreefolds.NativeGenusSixConstructionClosedQuotientCharts
import FanoThreefolds.NativeGenusSixConstructionSpecialBranchIdeals
import FanoThreefolds.NativeGenusSixConstructionSpecialFinite

open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u

namespace FanoThreefolds.PanelE.GenusSix.DirectionChart

private theorem sectionMap_on_closed_quotient {X Y : Scheme.{u}} (p : X ⟶ Y)
    (R : X.IdealSheafData) (D : Y.IdealSheafData) (U : Y.affineOpens) (V : X.affineOpens)
    (pre : V.1 = p ⁻¹ᵁ U.1) (e : Γ(Y,U.1) ⧸ D.ideal U ≃+* Γ(X,V.1) ⧸ R.ideal V)
    (ev : ∀ b : Γ(Y,U.1), e (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (p.appLE U.1 V.1 pre.le b)) :
    ∃ θ : Γ(Y,U.1) ⧸ D.ideal U ≃+* Γ(R.subscheme,(R.subschemeι ≫ p) ⁻¹ᵁ U.1),
      ∀ b : Γ(Y,U.1), θ (Ideal.Quotient.mk _ b) = (R.subschemeι ≫ p).app U.1 b := by
  obtain ⟨W,hw⟩ := V
  change W = p ⁻¹ᵁ U.1 at pre
  subst W
  let V : X.affineOpens := ⟨p ⁻¹ᵁ U.1, hw⟩
  let c := (R.subschemeObjIso V).symm.commRingCatIsoToRingEquiv
  have fromSection (b : Γ(X,V.1)) : c (Ideal.Quotient.mk _ b) = R.subschemeι.app V.1 b := by
    rw [R.subschemeι_app V]
    rfl
  refine ⟨e.trans c, fun b => ?_⟩
  have coeff : e (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (p.app U.1 b) := by
    simpa only [Scheme.Hom.appLE_eq_app] using ev b
  exact (congrArg c coeff).trans ((fromSection (p.app U.1 b)).trans (by rw [Scheme.Hom.comp_app]; rfl))

variable {k : Type u} [Field k] [CharZero k] {ι : Type*}
    (G : ι → polyGrading k 6 2) (F : polyGrading k 7 2) (hc : Square.vertexScalar F ≠ 0)

/-- Restriction of the actual special projection to the translated-vertex section is
a closed immersion whose kernel is the complete scheme-theoretic branch ideal. -/
theorem special_branch_image :
    IsClosedImmersion ((ramificationIdeal G F).subschemeι ≫ specialProjection G F hc) ∧
      ((ramificationIdeal G F).subschemeι ≫ specialProjection G F hc).ker = branchIdeal G F := by
  let π := specialProjection G F hc
  let D := branchIdeal G F
  let R := ramificationIdeal G F
  letI : IsFinite π := (specialProjection_finite_flat_surjective G F hc).1
  letI : IsClosedImmersion R.subschemeι := IsClosedImmersion.instSubschemeι R
  let U (a : Fin 7) : (closedQuadrics G).subscheme.affineOpens :=
    ⟨dirChart G a, isAffineOpen_subschemeChart (dirIncl G) a⟩
  let V (a : Fin 7) : (closedQuadrics (fullForms G F)).subscheme.affineOpens :=
    ⟨sheetChart G F a, isAffineOpen_subschemeChart (sheetIncl G F) a.succ⟩
  apply closed_image_of_quotient_charts (R.subschemeι ≫ π) D U (iSup_subschemeChart_eq_top (dirIncl G))
  intro a
  obtain ⟨e, he⟩ := (special_branch_chart G F hc a).2
  have eqD : D.ideal (U a) = Ideal.span {branchValue G F a} := branchIdeal_on_chart G F a
  have eqR : R.ideal (V a) = Ideal.span {vertexRatio G F a} := ramificationIdeal_on_chart G F a
  let comp := (Ideal.quotEquivOfEq eqD).trans (e.trans (Ideal.quotEquivOfEq eqR.symm))
  apply sectionMap_on_closed_quotient π R D (U a) (V a) (specialProjection_preimage G F hc a).symm comp
  intro b
  have pull : π.appLE (U a).1 (V a).1 (specialProjection_preimage G F hc a).ge b =
      baseChartMap G F hc a b := ConcreteCategory.congr_hom (specialProjection_appLE G F hc a) b
  calc
    _ = (Ideal.quotEquivOfEq eqR.symm) (e (Ideal.Quotient.mk _ b)) :=
      congrArg (fun z => (Ideal.quotEquivOfEq eqR.symm) (e z)) (Ideal.quotEquivOfEq_mk eqD b)
    _ = _ := (congrArg (Ideal.quotEquivOfEq eqR.symm) (he b)).trans
      ((Ideal.quotEquivOfEq_mk eqR.symm _).trans (congrArg (Ideal.Quotient.mk _) pull.symm))

/-- The natural map from R, through the entire doubled fibre, to its branch is
an isomorphism over the original direction variety. -/
theorem special_branch_thickening_iso :
    let π := specialProjection G F hc
    let D := branchIdeal G F
    let R := ramificationIdeal G F
    let M := D.comap π
    ∀ h : M ≤ R, IsIso (Scheme.IdealSheafData.inclusion h ≫
      Scheme.IdealSheafData.subschemeMap M D π (D.le_map_comap π)) := by
  intro π D R M h
  let z := Scheme.IdealSheafData.inclusion h
  let f := Scheme.IdealSheafData.subschemeMap M D π (D.le_map_comap π)
  obtain ⟨closed, kernel⟩ := special_branch_image G F hc
  letI : IsClosedImmersion (R.subschemeι ≫ π) := closed
  apply IsClosedImmersion.isIso_of_ker_eq (R.subschemeι ≫ π) D.subschemeι (z ≫ f)
  · dsimp only [z, f]
    rw [Category.assoc, Scheme.IdealSheafData.subschemeMap_subschemeι,
      Scheme.IdealSheafData.inclusion_subschemeι_assoc]
  · exact kernel.trans D.ker_subschemeι.symm

end FanoThreefolds.PanelE.GenusSix.DirectionChart
