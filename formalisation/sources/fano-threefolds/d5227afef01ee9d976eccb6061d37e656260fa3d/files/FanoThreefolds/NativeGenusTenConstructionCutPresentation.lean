import FanoThreefolds.NativeGenusTenConstructionAffineCharts

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelE.GenusSeven.Spinor (evaluateChart_dehom)
universe u
namespace FanoThreefolds.PanelE.GenusTen.Adjoint
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k]

abbrev Plane (k : Type u) [Field k] := AlgebraicGeometry.Proj (polyGrading k 13)
abbrev Lin (k : Type u) [Field k] := polyGrading k 13 1
abbrev Vars := ULift.{u} (Fin 5)

/-- Allow intermediate linear sections, including the supplied two rows. -/
def cut {n : ℕ} (L : Fin n → Lin k) : (Plane k).IdealSheafData :=
  adjointIdeal k ⊔ ⨆ b, PanelG.RegularCut.equationIdeal (L b)

theorem cut_two (L : Fin 2 → Lin k) : cut L = sectionIdeal L := rfl

abbrev cell (k : Type u) [Field k] (t : Fin 14) : (Plane k).affineOpens :=
  ⟨Proj.basicOpen (polyGrading k 13) (X t), isAffineOpen_basicOpen_X (R := k) t⟩

def dehomLin (t : Fin 14) : Lin k →ₗ[k] MvPolynomial (Fin 13) k :=
  ((aeval (fun a => (finSuccEquiv' t a).elim 1 (X (R := k)))) :
    MvPolynomial (Fin 14) k →ₐ[k] MvPolynomial (Fin 13) k).toLinearMap.comp
    (polyGrading k 13 1).subtype

theorem dehomLin_eq (t : Fin 14) (l : Lin k) : dehomLin t l = dehomCoeff k t l.val :=
  (dehomCoeff_eq_aeval k t l.val).symm

def graphAlgebra (i : Fin 6) : MvPolynomial (Fin 13) k →ₐ[k] MvPolynomial Vars.{u} k :=
  (MvPolynomial.renameEquiv k (Equiv.ulift : Vars.{u} ≃ Fin 5).symm).toAlgHom.comp
    (aeval ((chartVector i (X (R := k))) ∘ (pivotIndex i).succAbove))

theorem graphAlgebra_surjective (i : Fin 6) : Function.Surjective (graphAlgebra (k := k) i) :=
  (MvPolynomial.renameEquiv k (Equiv.ulift : Vars.{u} ≃ Fin 5).symm).surjective.comp
    (graphMap_surjective k i)

theorem graphAlgebra_kernel (i : Fin 6) :
    RingHom.ker (graphAlgebra (k := k) i).toRingHom =
      RingHom.ker (chartPresentation (adjointIdeal k).subschemeι (pivotIndex i)) := by
  rw [chartKernels]
  let e := MvPolynomial.renameEquiv k (Equiv.ulift : Vars.{u} ≃ Fin 5).symm
  ext x
  change e (graphMap k i x) = 0 ↔ graphMap k i x = 0
  exact e.map_eq_zero_iff

def evaluateRow (i : Fin 6) : Lin k →ₗ[k] MvPolynomial Vars.{u} k :=
  (graphAlgebra i).toLinearMap.comp (dehomLin (pivotIndex i))

theorem evaluateRow_eq (i : Fin 6) (l : Lin k) :
    evaluateRow i l = graphAlgebra i (dehomCoeff k (pivotIndex i) l.val) :=
  congrArg (graphAlgebra i) (dehomLin_eq (pivotIndex i) l)

/-- Each remaining equation is the original linear form evaluated on the graph,
with just a change of universe for the five indeterminates. -/
theorem evaluateRow_graph (i : Fin 6) (l : Lin k) :
    evaluateRow i l = MvPolynomial.renameEquiv k (Equiv.ulift : Vars.{u} ≃ Fin 5).symm
      (eval₂Hom C (chartVector i X) l.val) := by
  rw [evaluateRow_eq]
  exact congrArg (MvPolynomial.renameEquiv k (Equiv.ulift : Vars.{u} ≃ Fin 5).symm)
    (DFunLike.congr_fun (evaluateChart_dehom (C (σ := Fin 5) (R := k))
      (pivotIndex i) (chartVector i X) (chartVector_pivot i X)) l.val)

theorem row_local (l : Lin k) (t : Fin 14) :
    (PanelG.RegularCut.equationIdeal l).ideal (cell k t) =
      Ideal.span {sectionsChartEquiv k t (dehomLin t l)} := by
  rw [dehomLin_eq, ← Scheme.IdealSheafData.ker_subschemeι (PanelG.RegularCut.equationIdeal l),
    Scheme.Hom.ker_apply]
  exact ker_app_basicOpen_X_of_ker_eq_zeroScheme k l _ (Scheme.IdealSheafData.ker_subschemeι _) t

theorem rowFamily_local {n : ℕ} (L : Fin n → Lin k) (t : Fin 14) :
    (⨆ b, PanelG.RegularCut.equationIdeal (L b)).ideal (cell k t) =
      (Ideal.span (Set.range (dehomLin t ∘ L))).map (sectionsChartEquiv k t).toRingHom := by
  rw [Scheme.IdealSheafData.ideal_iSup, iSup_apply, Ideal.span_range_eq_iSup, Ideal.map_iSup]
  congr 1
  funext b
  rw [Ideal.map_span, Set.image_singleton]
  exact row_local _ _

theorem kernel_on_cell {Y : Scheme.{u}} (j : Y ⟶ Plane k) [QuasiCompact j] (t : Fin 14) :
    (RingHom.ker (chartPresentation j t)).map (sectionsChartEquiv k t).toRingHom =
      j.ker.ideal (cell k t) := by
  rw [Scheme.Hom.ker_apply]
  change ((RingHom.ker (j.app (cell k t).1).hom).comap (sectionsChartEquiv k t).toRingHom).map
    (sectionsChartEquiv k t).toRingHom = _
  exact Ideal.map_comap_of_surjective _ (sectionsChartEquiv k t).surjective _

/-- Equality of ideals on a pivot chart, before passing to the graph quotient. -/
theorem cut_kernel {n : ℕ} (L : Fin n → Lin k) {Y : Scheme.{u}} (j : Y ⟶ Plane k)
    [IsClosedImmersion j] (h : j.ker = cut L) (i : Fin 6) :
    RingHom.ker (chartPresentation j (pivotIndex i)) =
      RingHom.ker (graphAlgebra i).toRingHom ⊔
        Ideal.span (Set.range (dehomLin (pivotIndex i) ∘ L)) := by
  rw [graphAlgebra_kernel]
  let t := pivotIndex i
  let e := (sectionsChartEquiv k t).toRingHom
  apply (Ideal.relIsoOfBijective e (sectionsChartEquiv k t).bijective).symm.injective
  change (RingHom.ker (chartPresentation j t)).map e = Ideal.map e
    (RingHom.ker (chartPresentation (adjointIdeal k).subschemeι t) ⊔
      Ideal.span (Set.range (dehomLin t ∘ L)))
  rw [Ideal.map_sup, kernel_on_cell j t, kernel_on_cell (adjointIdeal k).subschemeι t,
    Scheme.IdealSheafData.ker_subschemeι (adjointIdeal k), h, cut,
    Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, rowFamily_local L t]

end
end FanoThreefolds.PanelE.GenusTen.Adjoint
