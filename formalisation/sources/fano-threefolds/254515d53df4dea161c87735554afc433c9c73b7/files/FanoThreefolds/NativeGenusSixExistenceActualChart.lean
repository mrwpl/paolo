import FanoThreefolds.NativeGenusSixExistenceConeChart
import FanoThreefolds.NativeGenusSixExistenceNineForms
import FanoThreefolds.NativeGenusSixExistencePivotSlots
import FanoThreefolds.NativeGenusSixExistenceChartPullback
import FanoThreefolds.NativeGenusSevenConstructionChartPresentation
import FanoThreefolds.NativeGenusNineConstructionPresentation

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.GenusSix.Existence
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

variable {k : Type u} [Field k] {n : ℕ}

/-- The actual ideal of the plane section and its prescribed restricted quadric. -/
abbrev originalIdeal (a : Index n → k) (column : Fin n → Fin 11) :=
  sectionIdeal (rows a column) (restrictQuadric (rows a column) (quadric a))

abbrev chartForms (a : Index n → k) (column : Fin n → Fin 11) (b : Fin 10) :=
  chartEquations a column (coneVector k b)

/-- Dehomogenizing the three linear forms and the quadric, then evaluating
the Plücker chart, gives exactly the four specialized equations. -/
theorem coneChartMap_equation (a : Index n → k) (column : Fin n → Fin 11) (b : Fin 10)
    (i : Equation) :
    coneChartMap k b (dehomCoeff k b.succ
      (nineForm (rows a column) (quadric a) (.inr i)).val) = chartForms a column b i := by
  have scalar (c : k) : dehomCoeff k b.succ (C c) = C c := by simp [dehomCoeff_eq_aeval]
  cases i <;> simp only [nineForm, rows, quadric, chartForms, chartEquations,
    Sum.elim_inl, Sum.elim_inr, map_sum, map_mul, scalar, coneChartMap_C, coneChartMap_dehom_X]

theorem originalChart_kernel (a : Index n → k) (column : Fin n → Fin 11) (b : Fin 10) :
    RingHom.ker (chartPresentation (originalIdeal a column).subschemeι b.succ) =
      RingHom.ker (coneChartMap k b) ⊔ Ideal.span (Set.range fun i : Equation =>
        dehomCoeff k b.succ (nineForm (rows a column) (quadric a) (.inr i)).val) := by
  have all : RingHom.ker (chartPresentation (originalIdeal a column).subschemeι b.succ) =
      Ideal.span (Set.range fun i : Nine =>
        dehomCoeff k b.succ (nineForm (rows a column) (quadric a) i).val) := by
    unfold originalIdeal
    rw [sectionIdeal_eq_nine]
    exact GenusSeven.Spinor.formsChartKernel nineDegree
      (nineForm (rows a column) (quadric a)) b.succ
  rw [all, coneChartMap_kernel]
  simp only [Ideal.span_range_eq_iSup, iSup_sum] <;> rfl

/-- Ring comparison for the entire specialized chart, with the coefficient
map pinned to the projective structure morphism. -/
theorem originalChart_equiv (a : Index n → k) (column : Fin n → Fin 11) (b : Fin 10) :
    let D := originalIdeal a column
    let A := ChartAlgebra (chartForms a column b)
    ∃ e : A ≃+* Γ(D.subscheme, subschemeChart D.subschemeι b.succ),
      ∀ c : k, e (algebraMap k A c) = chartPresentation D.subschemeι b.succ (C c) := by
  intro D A
  let R := coneChartMap k b
  let I := Ideal.span (Set.range (chartForms a column b))
  let J := Ideal.span (Set.range fun i : Equation =>
    dehomCoeff k b.succ (nineForm (rows a column) (quadric a) (.inr i)).val)
  let f := (Ideal.Quotient.mk I).comp R
  have onto : Function.Surjective R := coneChartMap_surjective k b
  have mapped : J.map R = I := by
    dsimp only [J, I]
    rw [Ideal.map_span, ← Set.range_comp]
    exact congrArg (fun h : Equation → MvPolynomial (ConeVars.{u} b) k => Ideal.span (Set.range h))
      (funext (coneChartMap_equation a column b))
  have ker : RingHom.ker f = RingHom.ker (chartPresentation D.subschemeι b.succ) := by
    change RingHom.ker ((Ideal.Quotient.mk I).comp R) = _
    rw [← RingHom.comap_ker, Ideal.mk_ker, ← mapped,
      Ideal.comap_map_of_surjective' R onto J, originalChart_kernel a column b, sup_comm]
  obtain ⟨e, agree⟩ := GenusNine.exists_presentation_equiv f (chartPresentation D.subschemeι b.succ)
    (Ideal.Quotient.mk_surjective.comp onto) (chartPresentation_surjective _ _) ker
  refine ⟨e, fun c => ?_⟩
  have pin : f (C c) = algebraMap k A c :=
    congrArg (Ideal.Quotient.mk I) (coneChartMap_C k b c)
  exact (congrArg e pin.symm).trans (agree (C c))

/-- Transfer the specialized smoothness statements back to the actual
projective intersection by the affine cover of the ten direction charts. -/
theorem originalSmooth (a : Index n → k) (column : Fin n → Fin 11)
    (cover : (⨆ b : Fin 10, subschemeChart (originalIdeal a column).subschemeι b.succ) = ⊤)
    (smooth : ∀ b : Fin 10, SmoothOfRelativeDimension 3 (chartProjection (chartForms a column b))) :
    SmoothOfRelativeDimension 3 ((originalIdeal a column).subschemeι ≫ projToSpecCoeff k 10) := by
  let D := originalIdeal a column
  let j := D.subschemeι
  let s := j ≫ projToSpecCoeff k 10
  refine HasRingHomProperty.of_iSup_eq_top (P := @SmoothOfRelativeDimension 3)
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 3))
    (fun b : Fin 10 => ⟨subschemeChart j b.succ, isAffineOpen_subschemeChart j b.succ⟩)
    cover fun b => ?_
  let A := ChartAlgebra (chartForms a column b)
  let U := subschemeChart j b.succ
  let ε : k ≃+* Γ(Spec (.of k), ⊤) := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  obtain ⟨e, pins⟩ := originalChart_equiv a column b
  have comp : (s.appLE ⊤ U le_top).hom.comp ε.toRingHom =
      e.toRingHom.comp (algebraMap k A) := by
    apply RingHom.ext
    intro c
    exact (chartPresentation_C j b.succ c).symm.trans (pins c).symm
  have localSmooth : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 3)
      (algebraMap k A) := by
    have q := smooth b
    rw [chartProjection, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 3)] at q
    exact q
  have iso := RingHom.locally_respectsIso
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 3))
  have h := iso.1 _ e localSmooth
  rw [← comp] at h
  have back := iso.2 _ ε.symm h
  rwa [RingHom.comp_assoc, show ε.toRingHom.comp ε.symm.toRingHom = RingHom.id _ from
    RingHom.ext ε.apply_symm_apply, RingHom.comp_id] at back

end
end FanoThreefolds.PanelE.GenusSix.Existence
