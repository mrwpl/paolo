import FanoThreefolds.APIGenusEightConstructionUnit09
import FanoThreefolds.APIGenusEightConstructionUnit06

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The small chart presentation uses the frozen family verbatim. -/
theorem rawFamily_eq (k : Type u) [Field k] : rawFamily k = pluckerQuadrics k := rfl
theorem rawGrass_eq (k : Type u) [Field k] : rawGrass k = grassmannIdeal k := rfl
theorem cutIdeal_eq_sectionIdeal {k : Type u} [Field k] (L : Fin 5 → polyGrading k 14 1) : cutIdeal L = sectionIdeal k L := rfl

theorem boundary_eq (k : Type u) [Field k] : boundary k = grassmannIdeal k ⊔ formIdeal k 1 (pivot k) := raw_boundary_eq k

theorem ambient_all_pivots {k : Type u} [Field k] [CharZero k] : ∃ x : (grassmannIdeal k).subscheme, ∀ t, x ∈ subschemeChart (grassmannIdeal k).subschemeι t := by
  let M := SampleRows.matrix k false
  have ha : matrixMinors M 0 = 1 := SampleRows.first k
  let x := sample (matrixMinors M) ha
  have h : x ∈ (grassmannIdeal k).support := sample_minors M ha
  obtain ⟨y,hy⟩ := (show x ∈ Set.range (grassmannIdeal k).subschemeι by rwa [Scheme.IdealSheafData.range_subschemeι])
  refine ⟨y,fun t => ?_⟩
  change (grassmannIdeal k).subschemeι y ∈ Proj.basicOpen (polyGrading k 14) (X t)
  rw [hy]; exact (sample_coord _ ha t).mpr (SampleRows.ambient_ne k t)

theorem boundary_all_pivots {k : Type u} [Field k] [CharZero k] : ∃ x : (boundary k).subscheme, ∀ t, t ≠ 0 → x ∈ subschemeChart (boundary k).subschemeι t := by
  let M := SampleRows.matrix k true
  have ha : matrixMinors M 1 = 1 := SampleRows.second k
  let x := sample (matrixMinors M) ha
  have h : x ∈ (boundary k).support := by
    rw [boundary_eq,Scheme.IdealSheafData.support_sup]
    refine ⟨sample_minors M ha,(form_mem_support (pivot k) x).mpr ?_⟩
    exact fun hn => ((sample_coord _ ha 0).mp hn) (SampleRows.missing k)
  obtain ⟨y,hy⟩ := (show x ∈ Set.range (boundary k).subschemeι by rwa [Scheme.IdealSheafData.range_subschemeι])
  refine ⟨y,fun t ht => ?_⟩
  change (boundary k).subschemeι y ∈ Proj.basicOpen (polyGrading k 14) (X t)
  rw [hy]; exact (sample_coord _ ha t).mpr (SampleRows.boundary_ne k t ht)

end FanoThreefolds.PanelE.API20261208.GenusEight.Frame
