import FanoThreefolds.NativeGenusNineConstructionModel
import FanoThreefolds.APIGenusEightConstructionUnit15
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HypersurfaceSmooth

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u v
namespace FanoThreefolds.PanelE.GenusNine
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k]

noncomputable abbrev affinePivot (k : Type u) [Field k] (t : Fin 14) :
    (AlgebraicGeometry.Proj (polyGrading k 13)).affineOpens :=
  ⟨Proj.basicOpen (polyGrading k 13) (X t), isAffineOpen_basicOpen_X (R := k) t⟩

theorem hyperplaneIdeal_pivot (l : polyGrading k 13 1) (t : Fin 14) :
    (hyperplaneIdeal k l).ideal (affinePivot k t) =
      Ideal.span {sectionsChartEquiv k t (dehomCoeff k t l.val)} := by
  rw [← Scheme.IdealSheafData.ker_subschemeι (hyperplaneIdeal k l), Scheme.Hom.ker_apply]
  exact ker_app_basicOpen_X_of_ker_eq_zeroScheme k l _ (Scheme.IdealSheafData.ker_subschemeι _) t

variable {ι : Type v} (l : ι → polyGrading k 13 1)
variable (G : (AlgebraicGeometry.Proj (polyGrading k 13)).IdealSheafData) (t : Fin 14)

noncomputable def ambientLinearIdeal : Ideal (MvPolynomial (Fin 13) k) :=
  Ideal.span (Set.range fun i => dehomCoeff k t (l i).val)

noncomputable def relativeLinearIdeal :
    Ideal Γ(G.subscheme, subschemeChart G.subschemeι t) :=
  (ambientLinearIdeal l t).map (chartPresentation G.subschemeι t)

theorem linearFamily_pivot :
    (⨆ i, hyperplaneIdeal k (l i)).ideal (affinePivot k t) =
      (ambientLinearIdeal l t).map (sectionsChartEquiv k t).toRingHom := by
  rw [Scheme.IdealSheafData.ideal_iSup, iSup_apply, ambientLinearIdeal, Ideal.span_range_eq_iSup,
    Ideal.map_iSup]
  congr 1
  funext i
  rw [Ideal.map_span, Set.image_singleton]
  exact hyperplaneIdeal_pivot (l i) t

theorem embedded_chart_ideal {Y : Scheme.{u}}
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 13)) [QuasiCompact j] :
    (RingHom.ker (chartPresentation j t)).map (sectionsChartEquiv k t).toRingHom =
      j.ker.ideal (affinePivot k t) := by
  rw [Scheme.Hom.ker_apply]
  change ((RingHom.ker (j.app (affinePivot k t).1).hom).comap
    (sectionsChartEquiv k t).toRingHom).map (sectionsChartEquiv k t).toRingHom = _
  exact Ideal.map_comap_of_surjective _ (sectionsChartEquiv k t).surjective _

theorem linearCut_kernel {Y : Scheme.{u}} (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 13))
    [QuasiCompact j]
    (h : j.ker = G ⊔ ⨆ i, hyperplaneIdeal k (l i)) :
    RingHom.ker (chartPresentation j t) = RingHom.ker (chartPresentation G.subschemeι t) ⊔
      ambientLinearIdeal l t := by
  let e := (sectionsChartEquiv k t).toRingHom
  apply (Ideal.relIsoOfBijective e (sectionsChartEquiv k t).bijective).symm.injective
  change (RingHom.ker (chartPresentation j t)).map (sectionsChartEquiv k t).toRingHom = _
  change _ = (RingHom.ker (chartPresentation G.subschemeι t) ⊔ ambientLinearIdeal l t).map (sectionsChartEquiv k t).toRingHom
  rw [Ideal.map_sup, embedded_chart_ideal, embedded_chart_ideal, Scheme.IdealSheafData.ker_subschemeι,
    h, Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, linearFamily_pivot]

/-- Restricting any family of hyperplanes to the closed ambient scheme
and quotienting its actual chart ring gives exactly the chart on the supplied
scheme-theoretic intersection. -/
noncomputable def linearCutChartEquiv {Y : Scheme.{u}} (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 13))
    [IsClosedImmersion j] (h : j.ker = G ⊔ ⨆ i, hyperplaneIdeal k (l i)) :
    (Γ(G.subscheme, subschemeChart G.subschemeι t) ⧸ relativeLinearIdeal l G t) ≃+*
      Γ(Y, subschemeChart j t) := by
  let p := chartPresentation G.subschemeι t
  let q := Ideal.Quotient.mk (relativeLinearIdeal l G t)
  have ker : RingHom.ker (q.comp p) = RingHom.ker (chartPresentation j t) := by
    rw [← RingHom.comap_ker, Ideal.mk_ker, relativeLinearIdeal,
      Ideal.comap_map_of_surjective' p (chartPresentation_surjective _ _),
      linearCut_kernel l G t j h, sup_comm]
  exact FanoThreefolds.PanelE.API20261208.GenusEight.Frame.samePresentation
    (q.comp p) (chartPresentation j t)
    ((Ideal.Quotient.mk_surjective).comp (chartPresentation_surjective _ _))
    (chartPresentation_surjective j t) ker

end FanoThreefolds.PanelE.GenusNine
