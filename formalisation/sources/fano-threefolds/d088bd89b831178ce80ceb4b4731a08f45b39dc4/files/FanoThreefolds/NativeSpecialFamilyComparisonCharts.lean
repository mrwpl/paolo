import FanoThreefolds.NativeSpecialFamilyComparisonPresentation
import FanoThreefolds.NativeGenusSevenExistencePolynomialExtension
import FanoThreefolds.APIGenusEightConstructionUnit19

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open FanoThreefolds.PanelE.GenusSix FanoThreefolds.PanelE.GenusSix.Existence
open FanoThreefolds.PanelE.GenusSeven.Existence.PolynomialExtension
open FanoThreefolds.PanelE.API20261208.GenusEight.Jets (Full full_of_affine_expected)

universe u
namespace FanoThreefolds.PanelF.SpecialFamilyComparison.GM
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

theorem variables_card (b : Fin 10) : Nat.card (ConeVars.{u} b) = 7 :=
  (Nat.card_congr (coneVarsEquiv b)).trans (Nat.card_fin 7)

variable {k : Type u} [Field k]

abbrev fieldEquations (A : Forms k) (b : Fin 10) :=
  equations (fieldForms A) b (coneChartMap k b)

/-- The Jacobian test follows from the smoothness and dimension of the
prescribed section. This applies even to an empty direction chart. -/
theorem full (A : Forms k) (good : Admissible A) (b : Fin 10) : Full (fieldEquations A b) := by
  letI : Finite (ConeVars.{u} b) := Finite.of_equiv (Fin 7) (coneVarsEquiv b).symm
  letI : Smooth (projection A) := good.2.1
  have ker : (inclusion A).ker = incidence (fieldForms A) :=
    (ideal A).ker_subschemeι.trans (field_ideal A)
  obtain ⟨e,comp⟩ := presented_chart (inclusion A) (fieldForms A) ker b (coneChartMap k b)
    (coneChartMap_surjective k b) (coneChartMap_C k b) (coneChartMap_kernel k b)
  exact full_of_affine_expected (projection A) _ (fieldEquations A b) e comp
    (isAffineOpen_subschemeChart (inclusion A) b.succ) (d := 3) (variables_card b) good.2.2.le

private theorem dehom_map {R S : Type u} [CommRing R] [CommRing S] (h : R →+* S)
    (t : Fin 11) (P : MvPolynomial (Fin 11) R) :
    MvPolynomial.map h (dehomCoeff R t P) = dehomCoeff S t (MvPolynomial.map h P) := by
  have eqn : (MvPolynomial.map h).comp (dehomCoeff R t) = (dehomCoeff S t).comp (MvPolynomial.map h) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [dehomCoeff_eq_aeval]
    · intro j; cases e : finSuccEquiv' t j <;> simp [dehomCoeff_eq_aeval,e]
  exact RingHom.congr_fun eqn P

def coneAlgebra (k : Type u) [Field k] (b : Fin 10) :
    MvPolynomial (Fin 10) k →ₐ[k] MvPolynomial (ConeVars.{u} b) k :=
  { coneChartMap k b with commutes' := coneChartMap_C k b }

abbrev relativeGraph (k : Type u) [Field k] (b : Fin 10) : Graph (LineRing k) b :=
  extend (Fin 1) (coneAlgebra k b)

variable (A : Forms (LineRing k)) (b : Fin 10)

abbrev chart := subschemeChart (embed A) b.succ
abbrev relativeEquations := equations (familyForms A) b (relativeGraph k b)
abbrev relativeAlgebra := algebra (familyForms A) b (relativeGraph k b)

theorem relative_kernel : RingHom.ker (relativeGraph k b) = coneRelations (familyForms A) b := by
  have original : RingHom.ker (coneAlgebra k b).toRingHom =
      Ideal.span (Set.range fun i : Fin 5 => dehomCoeff k b.succ (coneQuadric k i).val) :=
    coneChartMap_kernel k b
  rw [relativeGraph,ker_extend,original,Ideal.map_span,← Set.range_comp,coneRelations]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext i
  exact dehom_map (C : k →+* LineRing k) b.succ (coneQuadric k i).val

/-- Presentation of the ring of the actual chart on the total space. -/
theorem relative_chart :
    ∃ e : relativeAlgebra A b ≃+* Γ(total A,chart A b),
      ((project A).appLE ⊤ (chart A b) le_top).hom.comp
        (Scheme.ΓSpecIso (.of (LineRing k))).symm.commRingCatIsoToRingEquiv.toRingHom =
      e.toRingHom.comp (algebraMap (LineRing k) (relativeAlgebra A b)) :=
  presented_chart (embed A) (familyForms A) (familyIdeal A).ker_subschemeι b (relativeGraph k b)
    (extend_surjective (ι := Fin 1) (coneAlgebra k b) (coneChartMap_surjective k b))
    (extend_C (coneAlgebra k b)) (relative_kernel A b)

def chartEquiv := (relative_chart A b).choose

theorem chart_over :
    ((project A).appLE ⊤ (chart A b) le_top).hom.comp
        (Scheme.ΓSpecIso (.of (LineRing k))).symm.commRingCatIsoToRingEquiv.toRingHom =
      (chartEquiv A b).toRingHom.comp (algebraMap (LineRing k) (relativeAlgebra A b)) :=
  (relative_chart A b).choose_spec

theorem specialize_equations (h : LineRing k →+* k) (scalar : h.comp C = RingHom.id k) :
    (fun i => MvPolynomial.map h (relativeEquations A b i)) = fieldEquations (mapForms h A) b := by
  funext i
  have row : MvPolynomial.map h (cut (familyForms A) b i) = cut (fieldForms (mapForms h A)) b i := by
    rw [cut,cut,dehom_map,specialize_form A h scalar]
  exact (map_extend_specialize (coneAlgebra k b) h scalar (cut (familyForms A) b i)).trans
    (congrArg (coneChartMap k b) row)

end
end FanoThreefolds.PanelF.SpecialFamilyComparison.GM
