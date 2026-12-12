import FanoThreefolds.NativeGenusSevenConstructionAffineCharts
import FanoThreefolds.APIGenusEightConstructionUnit24
import FanoThreefolds.APIGenusEightConstructionUnit19

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.API20261208.GenusEight
universe u
namespace FanoThreefolds.PanelE.GenusSeven.Flag
open Spinor
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k]
abbrev Plane (k : Type u) [Field k] := AlgebraicGeometry.Proj (polyGrading k 15)
abbrev Lin (k : Type u) [Field k] := polyGrading k 15 1
abbrev Vars := ULift.{u} (Fin 10)

def cut {n : ℕ} (L : Fin n → Lin k) : (Plane k).IdealSheafData :=
  spinorIdeal k ⊔ ⨆ a, PanelG.RegularCut.equationIdeal (L a)

abbrev cell (k : Type u) [Field k] (j : Fin 16) : (Plane k).affineOpens :=
  ⟨Proj.basicOpen (polyGrading k 15) (X j), isAffineOpen_basicOpen_X (R := k) j⟩

def dehomLin (j : Fin 16) : Lin k →ₗ[k] MvPolynomial (Fin 15) k :=
  ((aeval (fun i => (finSuccEquiv' j i).elim 1 (X (R := k)))) :
    MvPolynomial (Fin 16) k →ₐ[k] MvPolynomial (Fin 15) k).toLinearMap.comp
    (polyGrading k 15 1).subtype

theorem dehomLin_eq (j : Fin 16) (l : Lin k) : dehomLin j l = dehomCoeff k j l.val :=
  (dehomCoeff_eq_aeval k j l.val).symm

def graphAlgebra (j : Fin 16) : MvPolynomial (Fin 15) k →ₐ[k] MvPolynomial Vars.{u} k :=
  (MvPolynomial.renameEquiv k (Equiv.ulift : Vars.{u} ≃ Fin 10).symm).toAlgHom.comp
    (aeval ((chartVector j (X (R := k))) ∘ j.succAbove))

theorem graphAlgebra_surjective (j : Fin 16) : Function.Surjective (graphAlgebra (k := k) j) :=
  (MvPolynomial.renameEquiv k (Equiv.ulift : Vars.{u} ≃ Fin 10).symm).surjective.comp
    (graphMap_surjective k j)

theorem graphAlgebra_kernel (j : Fin 16) :
    RingHom.ker (graphAlgebra (k := k) j).toRingHom =
      RingHom.ker (chartPresentation (spinorIdeal k).subschemeι j) := by
  rw [chartKernels]
  let e := MvPolynomial.renameEquiv k (Equiv.ulift : Vars.{u} ≃ Fin 10).symm
  ext x
  change e (graphMap k j x) = 0 ↔ graphMap k j x = 0
  exact e.map_eq_zero_iff

def evaluateRow (j : Fin 16) : Lin k →ₗ[k] MvPolynomial Vars.{u} k :=
  (graphAlgebra j).toLinearMap.comp (dehomLin j)

theorem evaluateRow_eq (j : Fin 16) (l : Lin k) :
    evaluateRow j l = graphAlgebra j (dehomCoeff k j l.val) :=
  congrArg (graphAlgebra j) (dehomLin_eq j l)

theorem row_local (l : Lin k) (j : Fin 16) :
    (PanelG.RegularCut.equationIdeal l).ideal (cell k j) =
      Ideal.span {sectionsChartEquiv k j (dehomLin j l)} := by
  rw [dehomLin_eq, ← Scheme.IdealSheafData.ker_subschemeι (PanelG.RegularCut.equationIdeal l),
    Scheme.Hom.ker_apply]
  exact ker_app_basicOpen_X_of_ker_eq_zeroScheme k l _ (Scheme.IdealSheafData.ker_subschemeι _) j

theorem rowFamily_local {n : ℕ} (L : Fin n → Lin k) (j : Fin 16) :
    (⨆ i, PanelG.RegularCut.equationIdeal (L i)).ideal (cell k j) =
      (Ideal.span (Set.range (dehomLin j ∘ L))).map (sectionsChartEquiv k j).toRingHom := by
  rw [Scheme.IdealSheafData.ideal_iSup,iSup_apply,Ideal.span_range_eq_iSup,Ideal.map_iSup]
  congr 1
  funext i
  rw [Ideal.map_span,Set.image_singleton]
  exact row_local _ _

theorem cut_shorten {n : ℕ} (L : Fin (n+1) → Lin k) (c : Fin n → k) :
    cut L = cut (Jets.shorter L c) ⊔ PanelG.RegularCut.equationIdeal (L 0) := by
  have onCells (t : Fin 16) :
      (⨆ i, PanelG.RegularCut.equationIdeal (L i)).ideal (cell k t) =
        ((⨆ i, PanelG.RegularCut.equationIdeal (Jets.shorter L c i)) ⊔
          PanelG.RegularCut.equationIdeal (L 0)).ideal (cell k t) := by
    rw [Scheme.IdealSheafData.ideal_sup,Pi.sup_apply,rowFamily_local,rowFamily_local,
      Jets.span_shorten (dehomLin t ∘ L) c, Ideal.map_sup, row_local]
    have sh : Jets.shorter (dehomLin t ∘ L) c = dehomLin t ∘ Jets.shorter L c := by
      funext i; simp [Function.comp_def, Jets.shorter]
    rw [sh,Ideal.map_span _ {((dehomLin t) ∘ L) 0},Set.image_singleton]
    rfl
  have cov := iSup_basicOpen_X_eq_top k 15
  have eqn := le_antisymm
    (Scheme.IdealSheafData.le_of_iSup_eq_top (cell k) cov fun t => (onCells t).le)
    (Scheme.IdealSheafData.le_of_iSup_eq_top (cell k) cov fun t => (onCells t).ge)
  simpa only [cut, sup_assoc] using congrArg (spinorIdeal k ⊔ ·) eqn

theorem kernel_on_cell {Y : Scheme.{u}} (i : Y ⟶ Plane k) [QuasiCompact i] (t : Fin 16) :
    (RingHom.ker (chartPresentation i t)).map (sectionsChartEquiv k t).toRingHom =
      i.ker.ideal (cell k t) := by
  rw [Scheme.Hom.ker_apply]
  change ((RingHom.ker (i.app (cell k t).1).hom).comap (sectionsChartEquiv k t).toRingHom).map
    (sectionsChartEquiv k t).toRingHom = _
  exact Ideal.map_comap_of_surjective _ (sectionsChartEquiv k t).surjective _

theorem cut_kernel {n : ℕ} (L : Fin n → Lin k) {Y : Scheme.{u}} (i : Y ⟶ Plane k)
    [IsClosedImmersion i] (h : i.ker = cut L) (t : Fin 16) :
    RingHom.ker (chartPresentation i t) = RingHom.ker (graphAlgebra t).toRingHom ⊔
      Ideal.span (Set.range (dehomLin t ∘ L)) := by
  rw [graphAlgebra_kernel]
  let e := (sectionsChartEquiv k t).toRingHom
  apply (Ideal.relIsoOfBijective e (sectionsChartEquiv k t).bijective).symm.injective
  change (RingHom.ker (chartPresentation i t)).map e = Ideal.map e
    (RingHom.ker (chartPresentation (spinorIdeal k).subschemeι t) ⊔
      Ideal.span (Set.range (dehomLin t ∘ L)))
  rw [Ideal.map_sup, kernel_on_cell i t, kernel_on_cell (spinorIdeal k).subschemeι t,
    Scheme.IdealSheafData.ker_subschemeι (spinorIdeal k), h, cut,
    Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, rowFamily_local L t]

end
end FanoThreefolds.PanelE.GenusSeven.Flag
