import FanoThreefolds.ClaudeGenusEightExistenceUnit04
import FanoThreefolds.ClaudeGenusEightExistenceUnit07
import FanoThreefolds.APIGenusEightConstructionUnit47
import FanoThreefolds.APIGenusEightConstructionUnit15

/-! Pivot-chart presentation of the universal family over the coefficient ring: on the
`t`-th standard chart, the universal cut is the quotient of the eight-variable polynomial ring
over the coefficients by the five substituted universal linear equations. -/

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame (Vars fifteen samePresentation samePresentation_apply)
universe u
namespace FanoThreefolds.PanelE.Claude20261209.GenusEight.RChart
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

section ring
variable (A : Type u) [CommRing A]

abbrev pivotOpen (t : Fin 15) : (AlgebraicGeometry.Proj (polyGrading A 14)).affineOpens :=
  ⟨Proj.basicOpen (polyGrading A 14) (X t), isAffineOpen_basicOpen_X (R := A) t⟩

theorem form_on_pivot (t : Fin 15) {d : ℕ} (F : polyGrading A 14 d) :
    (Ring.formIdeal A d F).ideal (pivotOpen A t) =
      Ideal.span {sectionsChartEquiv A t (dehomCoeff A t F.val)} := by
  rw [← Scheme.IdealSheafData.ker_subschemeι (Ring.formIdeal A d F), Scheme.Hom.ker_apply]
  exact ker_app_basicOpen_X_of_ker_eq_zeroScheme A F _ (Scheme.IdealSheafData.ker_subschemeι _) t

theorem sum_values {ι : Type*} (I : ι → (AlgebraicGeometry.Proj (polyGrading A 14)).IdealSheafData)
    (p : ι → MvPolynomial (Fin 14) A) (t : Fin 15)
    (h : ∀ i, (I i).ideal (pivotOpen A t) = Ideal.span {sectionsChartEquiv A t (p i)}) :
    (⨆ i, I i).ideal (pivotOpen A t) =
      (Ideal.span (Set.range p)).map (sectionsChartEquiv A t).toRingHom := by
  rw [Scheme.IdealSheafData.ideal_iSup, iSup_apply, Ideal.span_range_eq_iSup, Ideal.map_iSup]
  congr 1; funext i; rw [Ideal.map_span, Set.image_singleton]; exact h i

variable {A}
variable {Y : Scheme.{u}} (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading A 14)) [IsClosedImmersion j]

theorem kernel_of_pivot_value (t : Fin 15) (J : Ideal (MvPolynomial (Fin 14) A))
    (h : j.ker.ideal (pivotOpen A t) = J.map (sectionsChartEquiv A t).toRingHom) :
    RingHom.ker (chartPresentation j t) = J := by
  let U := pivotOpen A t
  let e := sectionsChartEquiv A t
  change (RingHom.ker (j.app U.1).hom).comap e.toRingHom = J
  rw [← Scheme.Hom.ker_apply, h]; exact Ideal.comap_map_of_bijective e.toRingHom e.bijective (I := J)

def cutMap {ι : Type*} (L : ι → polyGrading A 14 1) (t : Fin 15) :=
  (Ideal.Quotient.mk (Ideal.span (Set.range fun i => minorSubst A t (dehomCoeff A t (L i).val)))).comp
    (minorSubst A t).toRingHom

theorem cut_kernel_of_values {ι : Type*} (L : ι → polyGrading A 14 1)
    (G : (AlgebraicGeometry.Proj (polyGrading A 14)).IdealSheafData)
    (I : ι → (AlgebraicGeometry.Proj (polyGrading A 14)).IdealSheafData)
    (ker : j.ker = G ⊔ ⨆ i, I i) (t : Fin 15)
    (hg : G.ideal (pivotOpen A t) = (RingHom.ker (minorSubst A t).toRingHom).map (sectionsChartEquiv A t).toRingHom)
    (hl : ∀ i, (I i).ideal (pivotOpen A t) = Ideal.span {sectionsChartEquiv A t (dehomCoeff A t (L i).val)}) :
    RingHom.ker (cutMap L t) = RingHom.ker (chartPresentation j t) := by
  let J := Ideal.span (Set.range fun i => dehomCoeff A t (L i).val)
  have mapJ : J.map (minorSubst A t).toRingHom =
      Ideal.span (Set.range fun i => minorSubst A t (dehomCoeff A t (L i).val)) := by
    rw [Ideal.map_span, ← Set.range_comp]; rfl
  rw [cutMap,← RingHom.comap_ker,Ideal.mk_ker,← mapJ,
    Ideal.comap_map_of_surjective' (minorSubst A t).toRingHom (minorSubst_surjective A t) J,sup_comm]
  symm; apply kernel_of_pivot_value
  rw [ker,Scheme.IdealSheafData.ideal_sup,Pi.sup_apply,Ideal.map_sup,hg,sum_values A I _ t hl]

end ring

section field
variable (k : Type u) [Field k]

theorem eval_quadrics {R : Type u} [CommRing R] (φ : MvPolynomial (Fin 15) (Coeff k) →+* R)
    (i : Fin 15) : φ (Ring.quadrics (Coeff k) i).val = fifteen (fun j => φ (X j)) i := by
  rw [← Ring.map_quadrics (algebraMap k (Coeff k)) i, Ring.quadrics_field]
  have h := API20261208.GenusEight.Frame.eval_quadric
    (φ.comp (MvPolynomial.map (algebraMap k (Coeff k)))) i
  simpa using h

theorem grass_on_pivot (t : Fin 15) :
    (Ring.grass (Coeff k)).ideal (pivotOpen (Coeff k) t) =
      (RingHom.ker (minorSubst (Coeff k) t).toRingHom).map (sectionsChartEquiv (Coeff k) t).toRingHom := by
  rw [minorSubst_kernel_of_eval (Coeff k) t (fun i => (Ring.quadrics (Coeff k) i).val)
    (fun φ i => eval_quadrics k φ i)]
  exact sum_values (Coeff k) _ _ t (fun i => form_on_pivot (Coeff k) t _)

abbrev univι := (Ring.univ k).subschemeι

theorem univ_cut_kernel (t : Fin 15) :
    RingHom.ker (cutMap (Ring.uLin k) t) = RingHom.ker (chartPresentation (univι k) t) :=
  cut_kernel_of_values (univι k) (Ring.uLin k) (Ring.grass (Coeff k))
    (fun i => Ring.formIdeal (Coeff k) 1 (Ring.uLin k i))
    (Scheme.IdealSheafData.ker_subschemeι _) t (grass_on_pivot k t)
    (fun _ => form_on_pivot (Coeff k) t _)

/-- The eight-variable presentation of the universal family on a pivot chart. -/
abbrev ChartRing (t : Fin 15) :=
  MvPolynomial (Vars.{u} t) (Coeff k) ⧸
    Ideal.span (Set.range fun i => minorSubst (Coeff k) t (dehomCoeff (Coeff k) t (Ring.uLin k i).val))

def chartEquiv (t : Fin 15) :
    ChartRing k t ≃+* Γ((Ring.univ k).subscheme, subschemeChart (univι k) t) :=
  samePresentation (cutMap (Ring.uLin k) t) (chartPresentation (univι k) t)
    (Ideal.Quotient.mk_surjective.comp (minorSubst_surjective (Coeff k) t))
    (chartPresentation_surjective _ t) (univ_cut_kernel k t)

theorem chartEquiv_apply (t : Fin 15) (v : MvPolynomial (Fin 14) (Coeff k)) :
    chartEquiv k t (cutMap (Ring.uLin k) t v) = chartPresentation (univι k) t v :=
  samePresentation_apply _ _ _ _ _ v

theorem chart_structure_map (t : Fin 15) :
    ((Ring.project k).appLE ⊤ (subschemeChart (univι k) t) le_top).hom.comp
        (Scheme.ΓSpecIso (.of (Coeff k))).symm.commRingCatIsoToRingEquiv.toRingHom =
      (chartEquiv k t).toRingHom.comp (algebraMap (Coeff k) (ChartRing k t)) := by
  refine RingHom.ext fun a => ?_
  have h : cutMap (Ring.uLin k) t (C a) = algebraMap (Coeff k) (ChartRing k t) a :=
    congrArg (Ideal.Quotient.mk _) ((minorSubst (Coeff k) t).commutes a)
  exact (chartPresentation_C (univι k) t a).symm.trans
    ((chartEquiv_apply k t (C a)).symm.trans (congrArg (chartEquiv k t) h))

end field

end
end FanoThreefolds.PanelE.Claude20261209.GenusEight.RChart
