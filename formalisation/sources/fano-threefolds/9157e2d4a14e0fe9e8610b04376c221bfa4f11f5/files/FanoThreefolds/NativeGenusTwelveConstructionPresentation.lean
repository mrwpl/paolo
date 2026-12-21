import FanoThreefolds.NativeGenusTwelveConstructionEquations
import FanoThreefolds.NativeGenusNineConstructionPresentation
import FanoThreefolds.APIGenusEightConstructionUnit19
import StacksFrontier.AlgebraicGeometry.ProjectiveChart.HypersurfaceFinitePresentation
import StacksFrontier.AlgebraicGeometry.GrassmannianScheme.Smooth

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.API20261208.GenusEight
universe u v

namespace FanoThreefolds.PanelE.GenusTwelve
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev pivotOpen (R : Type u) [CommRing R] (q : Column) : (AmbientPlane R).affineOpens :=
  ⟨Proj.basicOpen (polyGrading R orderedDimension) (X (position q)),
    isAffineOpen_basicOpen_X (R := R) (position q)⟩

variable {R : Type u} [CommRing R] {ι : Type v}

theorem row_ideal_pivot (l : LinearForm R) (q : Column) :
    (rowIdeal l).ideal (pivotOpen R q) =
      Ideal.span {sectionsChartEquiv R (position q) (dehomCoeff R (position q) l.val)} := by
  rw [← Scheme.IdealSheafData.ker_subschemeι (rowIdeal l), Scheme.Hom.ker_apply]
  exact ker_app_basicOpen_X_of_ker_eq_zeroScheme R l _ (Scheme.IdealSheafData.ker_subschemeι _) _

def linearIdeal (L : ι → LinearForm R) (q : Column) : Ideal (MvPolynomial (Fin orderedDimension) R) :=
  Ideal.span (Set.range fun i => dehomCoeff R (position q) (L i).val)

theorem rows_ideal_pivot (L : ι → LinearForm R) (q : Column) :
    (⨆ i, rowIdeal (L i)).ideal (pivotOpen R q) =
      (linearIdeal L q).map (sectionsChartEquiv R (position q)).toRingHom := by
  rw [Scheme.IdealSheafData.ideal_iSup, iSup_apply, linearIdeal, Ideal.span_range_eq_iSup,
    Ideal.map_iSup]
  congr 1
  funext i
  rw [Ideal.map_span, Set.image_singleton]
  exact row_ideal_pivot (L i) q

variable {Y : Scheme.{u}} (j : Y ⟶ AmbientPlane R)

theorem chart_cover : (⨆ q : Column, subschemeChart j (position q)) = ⊤ :=
  ((Grassmannian.pluckerIndexEquiv 4 7).surjective.iSup_comp (subschemeChart j)).trans
    (iSup_subschemeChart_eq_top j)

theorem kernel_on_pivot [QuasiCompact j] (q : Column) :
    (RingHom.ker (chartPresentation j (position q))).map
      (sectionsChartEquiv R (position q)).toRingHom = j.ker.ideal (pivotOpen R q) := by
  rw [Scheme.Hom.ker_apply]
  change ((RingHom.ker (j.app (pivotOpen R q).1).hom).comap
    (sectionsChartEquiv R (position q)).toRingHom).map
      (sectionsChartEquiv R (position q)).toRingHom = _
  exact Ideal.map_comap_of_surjective _ (sectionsChartEquiv R (position q)).surjective _

variable [IsClosedImmersion j]

/-- This version over an arbitrary closed ambient subscheme also handles linear
sections of the reference member. -/
theorem linear_kernel (D : (AmbientPlane R).IdealSheafData) (L : ι → LinearForm R)
    (h : j.ker = D ⊔ ⨆ i, rowIdeal (L i)) (q : Column) :
    RingHom.ker (chartPresentation j (position q)) =
      RingHom.ker (chartPresentation D.subschemeι (position q)) ⊔ linearIdeal L q := by
  let e := (sectionsChartEquiv R (position q)).toRingHom
  apply (Ideal.relIsoOfBijective e (sectionsChartEquiv R (position q)).bijective).symm.injective
  change (RingHom.ker (chartPresentation j (position q))).map e = Ideal.map e
    (RingHom.ker (chartPresentation D.subschemeι (position q)) ⊔ linearIdeal L q)
  rw [Ideal.map_sup, kernel_on_pivot j q, kernel_on_pivot D.subschemeι q,
    Scheme.IdealSheafData.ker_subschemeι D, h, Scheme.IdealSheafData.ideal_sup,
    Pi.sup_apply, rows_ideal_pivot]

abbrev equationAlgebra (B : Net R) (q : Column) :=
  Polys R q ⧸ Ideal.span (Set.range (equations B q))

def quotientMap (B : Net R) (q : Column) :
    MvPolynomial (Fin orderedDimension) R →+* equationAlgebra B q :=
  (Ideal.Quotient.mk _).comp (substitution R q)

theorem quotientMap_C (B : Net R) (q : Column) (r : R) :
    quotientMap B q (C r) = algebraMap R (equationAlgebra B q) r :=
  congrArg (Ideal.Quotient.mk _) (substitution_C R q r)

theorem quotientMap_dehom_X (B : Net R) (q v : Column) :
    quotientMap B q (dehomCoeff R (position q) (X (position v))) =
      Ideal.Quotient.mk (Ideal.span (Set.range (equations B q)))
        (Grassmannian.plucker (universalFrame R q) v) :=
  congrArg (Ideal.Quotient.mk _) (substitution_dehom_X R q v)

variable (B : Net R) (ker : j.ker = familyIdeal B)
include ker

theorem presentation_kernel (q : Column) :
    RingHom.ker (quotientMap B q) = RingHom.ker (chartPresentation j (position q)) := by
  have image : (linearIdeal (familyRows B) q).map (substitution R q) =
      Ideal.span (Set.range (equations B q)) := by
    rw [linearIdeal, Ideal.map_span, ← Set.range_comp, equations_span]
    rfl
  have same : RingHom.ker (substitution R q) =
      RingHom.ker (chartPresentation (ambientIdeal R).subschemeι (position q)) := by
    ext p
    exact (chartRing R q).map_eq_zero_iff (x := chartPresentation (embedding R) (position q) p)
  rw [quotientMap, ← RingHom.comap_ker, Ideal.mk_ker, ← image,
    Ideal.comap_map_of_surjective' (substitution R q) (substitution_surjective R q)
      (linearIdeal (familyRows B) q), same, linear_kernel j _ (familyRows B) ker q, sup_comm]

/-- The actual ring of the indicated open on the supplied source. -/
theorem presentation (q : Column) :
    ∃ e : equationAlgebra B q ≃+* Γ(Y, subschemeChart j (position q)),
      ∀ p, e (quotientMap B q p) = chartPresentation j (position q) p :=
  GenusNine.exists_presentation_equiv (quotientMap B q) (chartPresentation j (position q))
    (Ideal.Quotient.mk_surjective.comp (substitution_surjective R q))
    (chartPresentation_surjective _ _) (presentation_kernel j B ker q)

def suppliedChart (q : Column) :
    equationAlgebra B q ≃+* Γ(Y, subschemeChart j (position q)) :=
  (presentation j B ker q).choose

theorem suppliedChart_apply (q : Column) (p : MvPolynomial (Fin orderedDimension) R) :
    suppliedChart j B ker q (quotientMap B q p) = chartPresentation j (position q) p :=
  (presentation j B ker q).choose_spec p

theorem suppliedChart_over (q : Column) :
    ((j ≫ projToSpecCoeff R orderedDimension).appLE ⊤ (subschemeChart j (position q)) le_top).hom.comp
      (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.toRingHom =
    (suppliedChart j B ker q).toRingHom.comp (algebraMap R (equationAlgebra B q)) := by
  apply RingHom.ext
  intro a
  exact (chartPresentation_C j _ a).symm.trans
    ((suppliedChart_apply j B ker q (C a)).symm.trans
      (congrArg (suppliedChart j B ker q) (quotientMap_C B q a)))

omit ker

theorem chartVars_card (q : Column) : Nat.card (ChartVars.{u} q) = 12 :=
  (Nat.card_congr (Grassmannian.chartIndexEquiv (k := 4) (n := 7) q)).trans
    ((Nat.card_congr Equiv.ulift).trans (Nat.card_fin 12))

section Field
variable {k : Type u} [Field k] {X : Scheme.{u}} (i : X ⟶ Plane k) [IsClosedImmersion i]
    (L : Net k) (hk : i.ker = sectionIdeal L)
include hk

/-- The nine rows have independent differentials at every point of the chart.
Only the given smoothness and the global upper dimension bound enter. -/
theorem full_of_supplied [Smooth (i ≫ projToSpecCoeff k orderedDimension)]
    (dim : topologicalKrullDim X ≤ 3) (q : Column) : Jets.Full (equations L q) := by
  have h : i.ker = familyIdeal L := hk.trans (familyIdeal_eq L).symm
  exact Jets.full_of_affine_expected (i ≫ projToSpecCoeff k orderedDimension) _ (equations L q)
    (suppliedChart i L h q) (suppliedChart_over i L h q)
    (isAffineOpen_subschemeChart i (position q)) (d := 3) (chartVars_card q) dim

theorem supplied_smooth_three [IsAlgClosed k] [Smooth (i ≫ projToSpecCoeff k orderedDimension)]
    (dim : topologicalKrullDim X ≤ 3) :
    SmoothOfRelativeDimension 3 (i ≫ projToSpecCoeff k orderedDimension) := by
  have h : i.ker = familyIdeal L := hk.trans (familyIdeal_eq L).symm
  refine HasRingHomProperty.of_iSup_eq_top (P := @SmoothOfRelativeDimension 3)
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 3))
    (fun q : Column => ⟨subschemeChart i (position q), isAffineOpen_subschemeChart i _⟩)
    (chart_cover i) fun q => ?_
  simpa only [chartVars_card] using Jets.locally_of_affine_full
    (i ≫ projToSpecCoeff k orderedDimension) _ (equations L q)
    (suppliedChart i L h q) (suppliedChart_over i L h q) (full_of_supplied i L hk dim q)

end Field
end
end FanoThreefolds.PanelE.GenusTwelve
