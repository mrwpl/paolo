import FanoThreefolds.LowGenusTranslatedForms

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial Opposite
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.QuadricNet

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {n : ℕ} {Y : Scheme.{u}}
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) (j : Fin (n+1))

/-- Vanishing of a homogeneous equation on one nonempty affine chart of an
integral embedded scheme detects vanishing on the entire scheme. -/
theorem equationIdeal_le_iff_chart [IsClosedImmersion i] [IsIntegral Y]
    [Nonempty (subschemeChart i j)] {d : ℕ} (F : polyGrading k n d) :
    PanelG.RegularCut.equationIdeal F ≤ i.ker ↔ chartPresentation i j (dehomCoeff k j F.val) = 0 := by
  let P := AlgebraicGeometry.Proj (polyGrading k n)
  let U : P.affineOpens := ⟨Proj.basicOpen (polyGrading k n) (X j),isAffineOpen_basicOpen_X (R := k) j⟩
  let I := PanelG.RegularCut.equationIdeal F
  let f := sectionsChartEquiv k j (dehomCoeff k j F.val)
  have localEq : I.ideal U = Ideal.span {f} := by
    rw [← I.ker_subschemeι,Scheme.Hom.ker_apply]
    exact ker_app_basicOpen_X_of_ker_eq_zeroScheme k F I.subschemeι I.ker_subschemeι j
  have localKer : i.ker.ideal U = RingHom.ker (i.app U.1).hom := Scheme.Hom.ker_apply i U
  constructor
  · intro inc
    exact (show f ∈ RingHom.ker (i.app U.1).hom from localKer ▸
      (Scheme.IdealSheafData.le_def.mp inc U) (localEq ▸ Ideal.mem_span_singleton_self f))
  · intro zero
    have incl : I.ideal U ≤ i.ker.ideal U := by
      rw [localEq,localKer]
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr zero)
    let UY := subschemeChart i j
    let witness : subschemeChart i j := Classical.choice ‹Nonempty (subschemeChart i j)›
    have inside : i (genericPoint Y) ∈ U.1 := (genericPoint_specializes witness.val).mem_open UY.isOpen witness.property
    have hη : i (genericPoint Y) ∈ I.support := by
      apply (Scheme.IdealSheafData.mem_supportSet_iff_of_mem (I := I) (U := U) inside).mpr
      have kerhit := (Scheme.IdealSheafData.mem_supportSet_iff_of_mem (I := i.ker) (U := U) inside).mp
        (i.range_subset_ker_support ⟨genericPoint Y,rfl⟩)
      rw [Scheme.mem_zeroLocus_iff] at kerhit ⊢
      exact fun a ha => kerhit a (incl ha)
    have support : Set.range i ⊆ (I.support : Set P) := by
      rintro _ ⟨y,rfl⟩
      exact ((genericPoint_specializes y).map i.continuous).mem_closed I.support.isClosed hη
    refine (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp (Closeds.closure_le.mpr support)).trans ?_
    simpa only [Scheme.IdealSheafData.vanishingIdeal_top,Scheme.nilradical_eq_bot,
      Scheme.IdealSheafData.map_bot,Closeds.coe_top,Set.image_univ] using
      (Scheme.IdealSheafData.map_vanishingIdeal i (⊤ : Closeds Y)).symm.le

private theorem presentation_constant (c : k) :
    chartPresentation i j (C c) =
      (projectionChartCoefficients (i ≫ projToSpecCoeff k n) (subschemeChart i j)).hom c := by
  rw [chartPresentation_C]
  let p := i ≫ projToSpecCoeff k n
  let U := subschemeChart i j
  have tri : p.appTop ≫ Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op = p.appLE ⊤ U le_top := by
    rw [← appLE_top_top_eq_appTop p (by simp)]
    exact p.appLE_map _ _
  exact (ConcreteCategory.congr_hom tri ((Scheme.ΓSpecIso (.of k)).inv c)).symm

theorem centered_eval_translate (c : Fin n → k) (b : MvPolynomial (Fin n) k) :
    letI := (projectionChartCoefficients (i ≫ projToSpecCoeff k n) (subschemeChart i j)).hom.toAlgebra
    aeval (centeredImageCoords i j c) (translate c b) = chartPresentation i j b := by
  letI := (projectionChartCoefficients (i ≫ projToSpecCoeff k n) (subschemeChart i j)).hom.toAlgebra
  let e : MvPolynomial (Fin n) k →ₐ[k] Γ(Y, subschemeChart i j) :=
    aeval (centeredImageCoords i j c)
  have h : e.toRingHom.comp (translate c).toRingHom = chartPresentation i j := by
    apply MvPolynomial.ringHom_ext
    · intro t
      change e (translate c (C t)) = _
      rw [translate,aeval_C,MvPolynomial.algebraMap_eq]
      change aeval (centeredImageCoords i j c) (C t) = _
      rw [aeval_C]
      exact (presentation_constant i j t).symm
    · intro a
      change e (translate c (X a)) = _
      rw [translate,aeval_X,map_add]
      change aeval (centeredImageCoords i j c) (X a) + aeval (centeredImageCoords i j c) (C (c a)) = _
      rw [aeval_X,aeval_C]
      exact sub_add_cancel _ _
  exact DFunLike.congr_fun h b

end FanoThreefolds.PanelE.QuadricNet
