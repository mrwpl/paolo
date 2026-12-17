import FanoThreefolds.APIGenusEightConstructionUnit27
import FanoThreefolds.APIGenusEightConstructionUnit28
import StacksFrontier.AlgebraicGeometry.ProjectiveChart.HypersurfaceChart

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k] {m : ℕ}
noncomputable abbrev affineCell (k : Type u) [Field k] (t : Fin 15) : (Plane k).affineOpens := ⟨Proj.basicOpen (polyGrading k 14) (X t), isAffineOpen_basicOpen_X (R := k) t⟩
variable (J : Lin k → (Plane k).IdealSheafData)
variable (onCell : ∀ t l, (J l).ideal (affineCell k t) = Ideal.span {sectionsChartEquiv k t (dehomLin t l)})
include onCell

theorem linearIdeal_local (L : Fin m → Lin k) (t : Fin 15) :
    (⨆ i, J (L i)).ideal (affineCell k t) = (Ideal.span (Set.range (dehomLin t ∘ L))).map (sectionsChartEquiv k t).toRingHom := by
  rw [Scheme.IdealSheafData.ideal_iSup,iSup_apply,Ideal.span_range_eq_iSup,Ideal.map_iSup]
  congr 1; funext i; rw [Ideal.map_span,Set.image_singleton]; exact onCell t _

theorem sumIdeal_shorten (L : Fin (m+1) → Lin k) (s : Fin m → k) : (⨆ i, J (L i)) = (⨆ i, J (Jets.shorter L s i)) ⊔ J (L 0) := by
  have eq (t : Fin 15) : (⨆ i, J (L i)).ideal (affineCell k t) = ((⨆ i, J (Jets.shorter L s i)) ⊔ J (L 0)).ideal (affineCell k t) := by
    rw [Scheme.IdealSheafData.ideal_sup,Pi.sup_apply,linearIdeal_local J onCell,linearIdeal_local J onCell, Jets.span_shorten (dehomLin t ∘ L) s, Ideal.map_sup,onCell]
    have hs : Jets.shorter (dehomLin t ∘ L) s = dehomLin t ∘ Jets.shorter L s := by funext i; simp [Function.comp_def,Jets.shorter]
    rw [hs,Ideal.map_span _ {((dehomLin t) ∘ L) 0},Set.image_singleton]; rfl
  have cover := iSup_basicOpen_X_eq_top k 14
  exact le_antisymm (Scheme.IdealSheafData.le_of_iSup_eq_top (affineCell k) cover fun t => (eq t).le) (Scheme.IdealSheafData.le_of_iSup_eq_top (affineCell k) cover fun t => (eq t).ge)

end FanoThreefolds.PanelE.API20261208.GenusEight.Frame