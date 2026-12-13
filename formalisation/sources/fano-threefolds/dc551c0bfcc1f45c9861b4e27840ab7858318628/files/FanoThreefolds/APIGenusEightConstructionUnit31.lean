import FanoThreefolds.APIGenusEightConstructionUnit08
import FanoThreefolds.APIGenusEightConstructionUnit19
import FanoThreefolds.APIGenusEightConstructionUnit30

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame
attribute [local instance] MvPolynomial.gradedAlgebra
set_option Elab.async false
variable {k : Type u} [Field k]

noncomputable abbrev equation (t : Fin 15) (l : Lin k) := minorSubst k t (dehomCoeff k t l.val)

theorem variables_card (t : Fin 15) : Nat.card (Vars.{u} t) = 8 :=
  (Nat.card_congr ((Grassmannian.chartIndexEquiv (k := 4) (n := 6) (plus t)).trans Equiv.ulift)).trans (Nat.card_fin 8)

def chartRegular {m : ℕ} (L : Fin m → Lin k) : Prop := ∀ t, Jets.Full (equation t ∘ L)

section
variable {m : ℕ} {Y : Scheme.{u}} (j : Y ⟶ Plane k) [IsClosedImmersion j]
    (L : Fin m → Lin k) (ker : j.ker = cutIdeal L)

theorem cutChartEquiv_apply (t : Fin 15) (v : MvPolynomial (Fin 14) k) : cutChartEquiv j L ker t (cutMap L t v) = chartPresentation j t v :=
  congrArg (fun b => (RingHom.quotientKerEquivOfSurjective (chartPresentation_surjective j t))
    (Ideal.quotEquivOfEq (cut_kernel j L ker t) b)) (RingHom.quotientKerEquivOfSurjective_symm_apply (f := cutMap L t) (Ideal.Quotient.mk_surjective.comp (minorSubst_surjective k t)) v)

private theorem cutChartEquiv_C (t : Fin 15) (a : k) :
    cutChartEquiv j L ker t (algebraMap k (Jets.Ring (equation t ∘ L)) a) = chartPresentation j t (C a) := by
  have h : cutMap L t (C a) = algebraMap k (Jets.Ring (equation t ∘ L)) a := congrArg (Ideal.Quotient.mk _) ((minorSubst k t).commutes a)
  exact (congrArg (cutChartEquiv j L ker t) h).symm.trans (cutChartEquiv_apply j L ker t (C a))

private theorem chart_structure_map (t : Fin 15) :
    ((j ≫ projToSpecCoeff k 14).appLE ⊤ (subschemeChart j t) le_top).hom.comp (Jets.coeffEquiv k).toRingHom =
      (cutChartEquiv j L ker t).toRingHom.comp (algebraMap k (Jets.Ring (equation t ∘ L))) :=
  RingHom.ext fun a => (chartPresentation_C j t a).symm.trans (cutChartEquiv_C j L ker t a).symm

include ker in
theorem chartRegular_of_expected {d : ℕ} (cnt : d+m=8) (sm : Smooth (j ≫ projToSpecCoeff k 14))
    (dim : topologicalKrullDim Y ≤ d) : chartRegular L := by
  letI := sm
  exact fun t => Jets.full_of_affine_expected (j ≫ projToSpecCoeff k 14) (subschemeChart j t)
    (equation t ∘ L) (cutChartEquiv j L ker t) (chart_structure_map j L ker t)
    (isAffineOpen_subschemeChart j t) ((variables_card t).trans cnt.symm) dim

include ker in
theorem smoothDim_of_chartRegular [IsAlgClosed k] (reg : chartRegular L) : SmoothOfRelativeDimension (8-m) (j ≫ projToSpecCoeff k 14) := by
  refine HasRingHomProperty.of_iSup_eq_top (P := @SmoothOfRelativeDimension (8-m)) (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (8-m)))
    (fun t : Fin 15 => ⟨subschemeChart j t,isAffineOpen_subschemeChart j t⟩) (iSup_subschemeChart_eq_top j) fun t => ?_
  exact (variables_card t) ▸ Jets.locally_of_affine_full (j ≫ projToSpecCoeff k 14) (subschemeChart j t)
    (equation t ∘ L) (cutChartEquiv j L ker t) (chart_structure_map j L ker t) (reg t)

theorem supplied_smoothDim [IsAlgClosed k] (L : Fin 5 → Lin k) (ker : j.ker = cutIdeal L) (sm : Smooth (j ≫ projToSpecCoeff k 14)) (dim : topologicalKrullDim Y = 3) : SmoothOfRelativeDimension 3 (j ≫ projToSpecCoeff k 14) :=
  smoothDim_of_chartRegular j L ker (chartRegular_of_expected j L ker (d := 3) rfl sm dim.le)
end

noncomputable abbrev sectionFlag {Y : Scheme.{u}} (j : Y ⟶ Plane k) (n : ℕ) := LinearFlag (rawGrass k) (rawFormIdeal k 1) j n

theorem form_lin_cell (t : Fin 15) (l : Lin k) : (rawFormIdeal k 1 l).ideal (affineCell k t) = Ideal.span {sectionsChartEquiv k t (dehomLin t l)} := by
  exact (form_on_pivot t l).trans (congrArg (fun p => Ideal.span {sectionsChartEquiv k t p}) (dehomLin_eq t l).symm)

theorem shorten_regular [CharZero k] {m : ℕ} (L : Fin (m+1) → Lin k) : chartRegular L → ∃ s : Fin m → k, chartRegular (Jets.shorter L s) := by
  classical
  letI (t : Fin 15) : Fintype (Vars.{u} t) := Fintype.ofFinite _
  exact regular_choice Vars.{u} (minorSubst k) L

theorem flag_of_regular [IsAlgClosed k] [CharZero k] {n : ℕ} (L : Fin n → Lin k) (h : chartRegular L) : ∃ (Y : Scheme.{u}) (j : Y ⟶ Plane k), sectionFlag j n ∧ j.ker = cutIdeal L := by
  have test {a : ℕ} (v : Fin a → Lin k) (hv : chartRegular v) {P : Scheme.{u}} (i : P ⟶ Plane k) [IsClosedImmersion i] (eq : i.ker = cutIdeal v) := smoothDim_of_chartRegular i v eq hv
  exact flag_of_chart_tests (rawGrass k) (rawFormIdeal k 1) form_lin_cell (@chartRegular k _ ) (@shorten_regular k _ _) (@test) L h

end FanoThreefolds.PanelE.API20261208.GenusEight.Frame
