import FanoThreefolds.NativeGenusNineConstructionChartIso
import FanoThreefolds.NativeGenusNineConstructionTransversalCover
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceChartRatio.PolynomialModel

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.GenusNine.Transversal

/-- Pulling the actual projective opens back to a normalized family gives the
principal opens of its eight transversal coordinates. -/
theorem chart_cover_family {k : Type u} [Field k] {T : Scheme.{u}}
    (a : T ⟶ (lagrangianIdeal k).subscheme) (t : Fin 14)
    (ht : (a ≫ (lagrangianIdeal k).subschemeι) ⁻¹ᵁ
      Proj.basicOpen (polyGrading k 13) (X t) = ⊤) :
    ⨆ m : Fin 3 → Bool, a ⁻¹ᵁ openChart k m = ⊤ := by
  let p := a ≫ (lagrangianIdeal k).subschemeι
  let s := p ≫ projToSpecCoeff k 13
  let q := Stacks.LinearSystemScheme.chartCoords p t ht
  obtain ⟨g, _, hg⟩ := recover_quotient_chart_at a t (positive t) (positive_slot t) ht
  let M := familyMatrix (positive t) g
  have exp : Primitive.expand q = increasingMinors M :=
    expand_of_ordered_family (positive t) g q hg
  have spans := transversal_span M q exp t (Stacks.LinearSystemScheme.chartCoords_self p t ht)
  have fieldMap := Stacks.LinearSystemScheme.eq_coordMor_chartCoords s p
    (congrArg (p ≫ ·) (coord_base_agrees k 13).symm) t ht
  have each (m : Fin 3 → Bool) : a ⁻¹ᵁ openChart k m = T.basicOpen (q (chartIndex m)) := by
    change a ⁻¹ᵁ (lagrangianIdeal k).subschemeι ⁻¹ᵁ _ = _
    rw [← Scheme.Hom.comp_preimage]
    change p ⁻¹ᵁ _ = _
    rw [fieldMap, Stacks.LinearSystemScheme.coordMor_preimage_basicOpen]
  simp_rw [each]
  exact (iSup_range (g := fun z : Γ(T, ⊤) => T.basicOpen z) (f := fun m => q (chartIndex m))).symm.trans
    (iSup_basicOpen_of_span_eq_top (X := T) ⊤ _ spans)

theorem iSup_transversal_eq_top (k : Type u) [Field k] :
    (⨆ m : Fin 3 → Bool, openChart k m) = ⊤ := by
  let l := (lagrangianIdeal k).subschemeι
  let V (t : Fin 14) := l ⁻¹ᵁ Proj.basicOpen (polyGrading k 13) (X t)
  have cover : (⨆ t, V t) = ⊤ := by
    change (⨆ t : Fin 14, l ⁻¹ᵁ Proj.basicOpen (polyGrading k 13) (X t)) = ⊤
    rw [← Scheme.Hom.preimage_iSup, Stacks.ProjectiveChart.iSup_basicOpen_X_eq_top]
    rfl
  apply top_unique
  rw [← cover]
  apply iSup_le
  intro t x hx
  let z : (V t).toScheme := ⟨x, hx⟩
  have full : ((V t).ι ≫ l) ⁻¹ᵁ Proj.basicOpen (polyGrading k 13) (X t) = ⊤ := by
    rw [Scheme.Hom.comp_preimage]
    exact (V t).ι_preimage_self
  obtain ⟨m, hm⟩ := Opens.mem_iSup.mp
    ((chart_cover_family (V t).ι t full).ge (show z ∈ ⊤ from trivial))
  exact Opens.mem_iSup.mpr ⟨m, hm⟩

end FanoThreefolds.PanelE.GenusNine.Transversal
