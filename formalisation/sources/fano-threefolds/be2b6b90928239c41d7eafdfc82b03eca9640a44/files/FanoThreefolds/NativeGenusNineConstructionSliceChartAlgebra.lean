import FanoThreefolds.NativeGenusNineConstructionSliceCharts
import FanoThreefolds.NativeGenusNineConstructionSliceQuotient
import FanoThreefolds.NativeGenusNineConstructionDisplayedMinors
import FanoThreefolds.NativeGenusNineConstructionCellPolynomials
import FanoThreefolds.NativeGenusNineConstructionPresentation

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
universe u
namespace FanoThreefolds.PanelE.GenusNine.TestSlice
open Transversal
attribute [local instance] MvPolynomial.gradedAlgebra

theorem six_restrictions {R : Type u} [CommRing R] (v : Fin 6 → R) (i : Fin 6) :
    sections (graphValues (Adjacent.mask false) v) i = bigCuts v i := by
  rw [Adjacent.bigCell_coordinates]
  fin_cases i <;> rfl

variable (k : Type u) [Field k]
noncomputable abbrev bigSub := substitution k (Adjacent.mask false)
noncomputable abbrev project := chartPresentation (inclusion k) 0
noncomputable abbrev argument := (Ideal.Quotient.mk (chartIdeal k)).comp (bigSub k)

theorem substitute_row (i : Fin 6) :
    bigSub k (dehomCoeff k 0 (rowForms k i).val) = bigCuts (X (R := k)) i := by
  let φ := (bigSub k).comp (dehomCoeff k 0)
  have vars : (fun j => φ (X j)) = graphValues (Adjacent.mask false) (X (R := k)) :=
    funext (substitution_dehom_X k (Adjacent.mask false))
  exact (row_value k φ i).trans ((congrArg (fun v => sections v i) vars).trans
    (six_restrictions (X (R := k)) i))

theorem chartIdeal_image : (ambientLinearIdeal (rowForms k) 0).map (bigSub k) = chartIdeal k := by
  rw [ambientLinearIdeal,Ideal.map_span,← Set.range_comp,chartIdeal]
  exact congrArg (fun r : Fin 6 → MvPolynomial (Fin 6) k => Ideal.span (Set.range r))
    (funext (substitute_row k))

theorem argument_kernel : RingHom.ker (argument k) = RingHom.ker (project k) := by
  let G := lagrangianIdeal k
  have kerSub : RingHom.ker (bigSub k) = RingHom.ker (chartPresentation G.subschemeι 0) := by
    ext p
    let x : Γ((lagrangianIdeal k).subscheme,openChart k (Adjacent.mask false)) :=
      chartPresentation (lagrangianIdeal k).subschemeι (chartIndex (Adjacent.mask false)) p
    exact (cellRing k (Adjacent.mask false)).map_eq_zero_iff (x := x)
  rw [argument, ← RingHom.comap_ker, Ideal.mk_ker, ← chartIdeal_image k,
    Ideal.comap_map_of_surjective' _ (substitution_surjective k (Adjacent.mask false)), kerSub,
    linearCut_kernel (rowForms k) G 0 (inclusion k) (Scheme.IdealSheafData.ker_subschemeι _),sup_comm]

private theorem chart_comparison :
    ∃ e : ChartAlgebra k ≃+* Γ(sliceScheme k,subschemeChart (inclusion k) 0),
      ∀ p : MvPolynomial (Fin 13) k, e (argument k p) = project k p :=
  exists_presentation_equiv (argument k) (project k)
    ((Ideal.Quotient.mk_surjective).comp (substitution_surjective k (Adjacent.mask false)))
    (chartPresentation_surjective _ _) (argument_kernel k)

noncomputable def actualRing : ChartAlgebra k ≃+* Γ(sliceScheme k,subschemeChart (inclusion k) 0) :=
  (chart_comparison k).choose

theorem actualRing_constant (a : k) : actualRing k (coeff k a) = project k (C a) := by
  have h : argument k (C a) = coeff k a := congrArg (Ideal.Quotient.mk _) (substitution_C k (Adjacent.mask false) a)
  rw [← h]
  exact (chart_comparison k).choose_spec (C a)

end FanoThreefolds.PanelE.GenusNine.TestSlice
