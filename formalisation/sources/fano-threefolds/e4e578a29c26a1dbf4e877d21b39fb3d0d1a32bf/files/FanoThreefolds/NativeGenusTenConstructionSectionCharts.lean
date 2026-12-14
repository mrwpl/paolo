import FanoThreefolds.NativeGenusTenConstructionChartVectors
import FanoThreefolds.NativeGenusTenConstructionChartEvaluation
import FanoThreefolds.NativeGenusTenConstructionPivotCover
import FanoThreefolds.NativeGenusSevenExistenceFibrePrime
import FanoThreefolds.PanelEPointProjAtlas

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelE.PointProjAtlas (coordRatio overlap_eq_basicOpen)
open FanoThreefolds.PanelE.GenusSeven.Existence (mem_chart_basicOpen_iff)

universe u
namespace FanoThreefolds.PanelE.GenusTen.Adjoint

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k] {Y : Scheme.{u}}
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 13)) [IsClosedImmersion j]

/-- A homogeneous equation imposed by the supplied closed immersion vanishes
in the structure ring of each of its standard affine opens. -/
theorem chart_form_zero {d : ℕ} (F : polyGrading k 13 d)
    (h : PanelG.RegularCut.equationIdeal F ≤ j.ker) (t : Fin 14) :
    chartPresentation j t (dehomCoeff k t F.val) = 0 := by
  let U : (AlgebraicGeometry.Proj (polyGrading k 13)).affineOpens :=
    ⟨Proj.basicOpen (polyGrading k 13) (X t), isAffineOpen_basicOpen_X (R := k) t⟩
  have localIdeal : (PanelG.RegularCut.equationIdeal F).ideal U =
      Ideal.span {sectionsChartEquiv k t (dehomCoeff k t F.val)} := by
    rw [← Scheme.IdealSheafData.ker_subschemeι (PanelG.RegularCut.equationIdeal F),
      Scheme.Hom.ker_apply]
    exact ker_app_basicOpen_X_of_ker_eq_zeroScheme k F _ (Scheme.IdealSheafData.ker_subschemeι _) t
  have mem : sectionsChartEquiv k t (dehomCoeff k t F.val) ∈ j.ker.ideal U := by
    apply (Scheme.IdealSheafData.le_def.mp h U)
    rw [localIdeal]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [Scheme.Hom.ker_apply] at mem
  exact RingHom.mem_ker.mp mem

theorem chart_values {R : Type*} [CommRing R] (h : adjointIdeal k ≤ j.ker)
    (t : Fin 14) (φ : Γ(Y, subschemeChart j t) →+* R) (q : Fin 35) :
    values (φ ∘ coordRatio j t) q = 0 := by
  let f := φ.comp ((chartPresentation j t).comp (dehomCoeff k t))
  have le : PanelG.RegularCut.equationIdeal (adjointQuadrics k q) ≤ j.ker :=
    (le_iSup (fun a => PanelG.RegularCut.equationIdeal (adjointQuadrics k a)) q).trans h
  exact (evalAdjointHom f q).symm.trans
    ((congrArg φ (chart_form_zero j _ le t)).trans (map_zero φ))

/-- Every scheme point of a closed subscheme of the split adjoint variety lies
on a mixed pivot. Take the prime of an arbitrary affine chart through the point
and reduce its normalized coordinates modulo that prime. -/
theorem pivot_cover (h : adjointIdeal k ≤ j.ker) :
    (⨆ i : Fin 6, subschemeChart j (pivotIndex i)) = ⊤ := by
  apply top_unique
  intro y _
  have cov : y ∈ ⨆ t : Fin 14, subschemeChart j t := by
    rw [iSup_subschemeChart_eq_top j]
    trivial
  obtain ⟨t, ht⟩ := TopologicalSpace.Opens.mem_iSup.mp cov
  let V := subschemeChart j t
  have aff : IsAffineOpen V := isAffineOpen_subschemeChart j t
  let z : V := ⟨y, ht⟩
  let P := aff.primeIdealOf z
  let φ := Ideal.Quotient.mk P.asIdeal
  have ne : φ ∘ coordRatio j t ≠ 0 := by
    intro zero
    have bad : φ (coordRatio j t t) = 0 := congrFun zero t
    have mem : coordRatio j t t ∈ P.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp bad
    rw [coordRatio, dehomCoeff_X_self, map_one] at mem
    exact P.isPrime.one_notMem mem
  obtain ⟨i, hi⟩ := exists_pivot (x := φ ∘ coordRatio j t) (chart_values j h t φ) ne
  have outside : coordRatio j t (pivotIndex i) ∉ P.asIdeal :=
    fun inside => hi (Ideal.Quotient.eq_zero_iff_mem.mpr inside)
  have hit : y ∈ Y.basicOpen (coordRatio j t (pivotIndex i)) :=
    (mem_chart_basicOpen_iff aff z _).mpr outside
  rw [← overlap_eq_basicOpen] at hit
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hit.2⟩

theorem supplied_cover (L : Fin 2 → polyGrading k 13 1) (ker : j.ker = sectionIdeal L) :
    (⨆ i : Fin 6, subschemeChart j (pivotIndex i)) = ⊤ := by
  apply pivot_cover j
  rw [ker, sectionIdeal]
  exact le_sup_left

/-- Over any test algebra, the two hyperplane equations on the graph are
the only remaining conditions on the five parameters of a normalized tuple. -/
theorem section_chart_iff {R : Type*} [CommRing R] (κ : k →+* R)
    (L : Fin 2 → polyGrading k 13 1) (i : Fin 6) (x : Fin 14 → R)
    (pivot : x (pivotIndex i) = 1) :
    ((∀ q, eval₂Hom κ x (adjointQuadrics k q).val = 0) ∧
      (∀ b, eval₂Hom κ x (L b).val = 0)) ↔
    ∃! a : Fin 5 → R, x = chartVector i a ∧
      ∀ b, eval₂Hom κ (chartVector i a) (L b).val = 0 := by
  constructor
  · rintro ⟨quad, lin⟩
    have van : ∀ q, values x q = 0 :=
      fun q => (eval_adjointQuadrics κ x q).symm.trans (quad q)
    have recov := chartVector_recover i x pivot van
    refine ⟨chartParameters i x, ⟨recov.symm, ?_⟩, ?_⟩
    · rw [recov]
      exact lin
    · intro a ha
      exact (chartParameters_chartVector i a).symm.trans
        (congrArg (chartParameters i) ha.1.symm)
  · rintro ⟨a, ⟨rfl, lin⟩, _⟩
    exact ⟨fun q => (eval_adjointQuadrics κ _ q).trans (chartVector_valid i a q), lin⟩

/-- On a mixed chart of the supplied source, the actual structure-ring
coordinates are the graph entries and satisfy both original hyperplanes. -/
theorem supplied_chart (L : Fin 2 → polyGrading k 13 1) (ker : j.ker = sectionIdeal L)
    (i : Fin 6) :
    let t := pivotIndex i
    ∃ a : Fin 5 → Γ(Y, subschemeChart j t), coordRatio j t = chartVector i a ∧
      ∀ b, eval₂Hom ((chartPresentation j t).comp C) (chartVector i a) (L b).val = 0 := by
  intro t
  have adj : adjointIdeal k ≤ j.ker := by rw [ker, sectionIdeal]; exact le_sup_left
  have pivot : coordRatio j t t = 1 := by rw [coordRatio, dehomCoeff_X_self, map_one]
  have van : ∀ q, values (coordRatio j t) q = 0 := chart_values j adj t (RingHom.id _)
  have recov := chartVector_recover i (coordRatio j t) pivot van
  refine ⟨chartParameters i (coordRatio j t), recov.symm, ?_⟩
  intro b
  have le : PanelG.RegularCut.equationIdeal (L b) ≤ j.ker := by
    rw [ker, sectionIdeal]
    exact (le_iSup (fun a => PanelG.RegularCut.equationIdeal (L a)) b).trans le_sup_right
  have ev : (chartPresentation j t).comp (dehomCoeff k t) =
      eval₂Hom ((chartPresentation j t).comp C) (coordRatio j t) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [dehomCoeff_eq_aeval]
    · intro a
      simp [coordRatio]
  rw [recov, ← ev]
  exact chart_form_zero j _ le t

end FanoThreefolds.PanelE.GenusTen.Adjoint
