import FanoThreefolds.NativeGenusTwelveRecognitionPluckerChart
import FanoThreefolds.NativeGenusTwelveRecognitionLinearProjection
import FanoThreefolds.NativeGenusTwelveRecognitionGeometricMark

/-! Scheme-theoretic containment and the full ideal of the ambient linear
section. Every homogeneous numerator is tested on the distinguished graph
chart. Only the source of the resulting closed immersion needs to be integral. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.GenusTwelveRecognition.Ordered
open GenusTwelve (Column orderedDimension position pivotOpen universalFrame grassmannianIdeal
  sectionIdeal contraction)
open PanelG.RegularCut (equationIdeal)
open PanelB.LinearSection (One embedding restrictForm equation_comap)
open GenusBound.GenericLine GenusBound.Projection LowGenus
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {Y : Scheme.{u}}

private theorem detect {P : Scheme.{u}} [IsIntegral Y] (j : Y ⟶ P) (I : P.IdealSheafData)
    (U : P.affineOpens) (inside : j (genericPoint Y) ∈ U.1)
    (incl : I.ideal U ≤ j.ker.ideal U) : I ≤ j.ker := by
  have hη : j (genericPoint Y) ∈ I.support := by
    apply (Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) (U := U) inside).mpr
    have kerhit := (Scheme.IdealSheafData.mem_support_iff_of_mem (I := j.ker) (U := U) inside).mp
      (j.range_subset_ker_support ⟨genericPoint Y,rfl⟩)
    exact P.zeroLocus_mono incl kerhit
  have support : Set.range j ⊆ (I.support : Set P) := by
    rintro _ ⟨y,rfl⟩
    exact ((genericPoint_specializes y).map j.continuous).mem_closed I.support.isClosed hη
  refine (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp
    (Closeds.closure_le.mpr support)).trans ?_
  simpa only [Scheme.IdealSheafData.vanishingIdeal_top,Scheme.nilradical_eq_bot,
    Scheme.IdealSheafData.map_bot,Closeds.coe_top,Set.image_univ] using
    (Scheme.IdealSheafData.map_vanishingIdeal j (⊤ : Closeds Y)).symm.le

theorem grassmannian_of_pivot [IsIntegral Y] (j : Y ⟶ GenusTwelve.Plane k)
    [IsClosedImmersion j]
    (inside : j (genericPoint Y) ∈ (pivotOpen k initial).1)
    (transfer : ∀ d : ℕ, ∀ F : polyGrading k orderedDimension d,
      aeval (values (universalFrame k initial)) F.val = 0 → equationIdeal F ≤ j.ker) :
    grassmannianIdeal k ≤ j.ker := by
  rw [← GenusTwelve.ambientIdeal_eq]
  refine detect j _ (pivotOpen k initial) inside ?_
  have eq : (GenusTwelve.embedding k).ker = GenusTwelve.ambientIdeal k :=
    Scheme.IdealSheafData.ker_subschemeι _
  rw [← eq,← GenusTwelve.kernel_on_pivot (GenusTwelve.embedding k) initial,
    ← GenusTwelve.kernel_on_pivot j initial]
  apply Ideal.map_mono
  intro P hp
  obtain ⟨G,eqG⟩ := dehom_surjective k (position initial) P
  obtain ⟨d,F,eqF⟩ := homogenize_at (position initial) G
  have h : dehomCoeff k (position initial) F.val = P := eqF.trans eqG
  have cell : aeval (values (universalFrame k initial)) F.val = 0 := by
    rw [cell_zero_iff,h]
    exact hp
  letI : Nonempty (subschemeChart j (position initial)) := ⟨⟨_,inside⟩⟩
  rw [← h]
  exact (QuadricNet.equationIdeal_le_iff_chart j (position initial) F).mp (transfer d F cell)

theorem swap_below (F : Ambient k) (s : F ∈ swaps k) :
    equationIdeal F ≤ grassmannianIdeal k := by
  rw [← GenusTwelve.ambientIdeal_eq]
  have cover : (⨆ q : Column, (pivotOpen k q).1) = ⊤ :=
    ((Grassmannian.pluckerIndexEquiv 4 7).surjective.iSup_comp
      (fun t => Proj.basicOpen (polyGrading k orderedDimension) (MvPolynomial.X t))).trans
      (iSup_basicOpen_X_eq_top k orderedDimension)
  apply Scheme.IdealSheafData.le_of_iSup_eq_top (pivotOpen k) cover
  intro q
  have localEq : (equationIdeal F).ideal (pivotOpen k q) =
      Ideal.span {sectionsChartEquiv k (position q) (dehomCoeff k (position q) F.val)} :=
    GenusTwelve.row_ideal_pivot F q
  have eq : (GenusTwelve.embedding k).ker = GenusTwelve.ambientIdeal k :=
    Scheme.IdealSheafData.ker_subschemeι _
  rw [localEq,← eq,Scheme.Hom.ker_apply]
  refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
  exact (cell_zero_iff q F.val).mp (LinearMap.mem_ker.mp (evaluate_swaps _ s))

private theorem span_below (T : Set (Ambient k)) (I : (GenusTwelve.Plane k).IdealSheafData)
    (van : ∀ F ∈ T, equationIdeal F ≤ I) (F : Ambient k) (h : F ∈ Submodule.span k T) :
    equationIdeal F ≤ I := by
  have e (G : Ambient k) : equationIdeal G ≤ I ↔ G ∈ LinearMap.ker (restrictForms I.subschemeι 1) := by
    rw [LinearMap.mem_ker,← equationIdeal_le_iff,I.ker_subschemeι]
  exact (e F).mpr ((Submodule.span_le.mpr (fun G hG => (e G).mp (van G hG))) h)

/-- All and only the rows of the recovered linear subspace are needed,
since alternation already holds in the ambient Grassmannian. -/
theorem section_join (B : GenusTwelve.Net k)
    (e : AlgebraicGeometry.Proj (polyGrading k 13) ⟶ GenusTwelve.Plane k)
    (L : Fin 196 → Ambient k) (span : Submodule.span k (Set.range L) = linearRelations B)
    (plane : LinearThirteenPlane e L) :
    sectionIdeal B = grassmannianIdeal k ⊔ e.ker := by
  have linear (F : Ambient k) (h : F ∈ linearRelations B) : equationIdeal F ≤ e.ker := by
    rw [← span] at h
    refine span_below (Set.range L) e.ker ?_ F h
    rintro _ ⟨i,rfl⟩
    rw [plane.2.2.1]
    exact le_iSup (fun i => equationIdeal (L i)) i
  have contracted (t : Fin 3) (c : Fin 7) :
      equationIdeal (contraction (B t) c) ≤ sectionIdeal B :=
    le_sup_of_le_right (le_iSup_of_le t (le_iSup_of_le c le_rfl))
  unfold sectionIdeal
  refine le_antisymm (sup_le le_sup_left (iSup_le fun t => iSup_le fun c =>
    le_sup_of_le_right (linear (contraction (B t) c) ?_))) (sup_le le_sup_left ?_)
  · rw [relations_eq]
    have mem : equation B (t,c) ∈ Submodule.span k (Set.range (equation B)) :=
      Submodule.subset_span (Set.mem_range_self (f := equation B) (t,c))
    exact (le_sup_right : Submodule.span k (Set.range (equation B)) ≤
      swaps k ⊔ Submodule.span k (Set.range (equation B))) mem
  · rw [plane.2.2.1]
    refine iSup_le fun i => ?_
    have h : L i ∈ linearRelations B := span.le (Submodule.subset_span (Set.mem_range_self i))
    unfold linearRelations at h
    refine span_below _ (sectionIdeal B) ?_ _ h
    rintro F (swap|⟨⟨t,c⟩,rfl⟩)
    · exact (swap_below F (Submodule.subset_span swap)).trans le_sup_left
    · exact contracted t c

section Graph

variable [IsIntegral Y] (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 13))
    [IsClosedImmersion i] (a : Fin 14) [Nonempty (subschemeChart i a)]
    (b : Coordinates k) (hb : Submodule.span k (Set.range b) = ⊤)

private theorem ordered_equation {d : ℕ} (F : polyGrading k orderedDimension d) :
    letI := chartAlgebra i a
    equationIdeal F ≤ (i ≫ embedding b hb).ker ↔
      aeval (fun t => normalized i a (b t).val) F.val = 0 := by
  letI := chartAlgebra i a
  let φ : MvPolynomial (Fin 14) k →ₐ[k] chart i a := aeval (PointProjAtlas.coordRatio i a)
  have read : (fun t => φ (b t).val) = fun t => normalized i a (b t).val :=
    funext fun _ => evaluate_ratios i a _
  rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.le_map_iff_comap_le]
  change (PanelB.LinearSection.equationIdeal orderedDimension d F).comap (embedding b hb) ≤ i.ker ↔ _
  rw [equation_comap]
  refine (QuadricNet.equationIdeal_le_iff_chart i a (restrictForm b F)).trans ?_
  change normalized i a (restrictForm b F).val = 0 ↔ _
  rw [← evaluate_ratios i a]
  change φ (aeval (fun t => (b t).val) F.val) = 0 ↔ _
  rw [comp_aeval_apply,read]

theorem graph_inside (w : chart i a) (nw : w ≠ 0) (x : Fin 3 → Fin 4 → chart i a)
    (read : ∀ q : Column, w^2 * normalized i a (b (position q)).val =
      Grassmannian.plucker (Net.graph w x) q) :
    grassmannianIdeal k ≤ (i ≫ embedding b hb).ker := by
  letI := chartAlgebra i a
  let j := i ≫ embedding b hb
  refine grassmannian_of_pivot j ?_ (fun _ F h => (ordered_equation i a b hb F).mpr
    (ordered_zero w nw x _ read F h))
  change (orderedVariable k initial).val ∉ (j (genericPoint Y)).asHomogeneousIdeal
  intro mem
  have e := (ordered_equation i a b hb (orderedVariable k initial)).mp
    (equation_of_generic j 1 _ mem)
  change aeval (R := k) (fun t => normalized i a (b t).val) (MvPolynomial.X (position initial)) = 0 at e
  rw [aeval_X] at e
  have h := read initial
  rw [e,mul_zero,pivot_value] at h
  exact pow_ne_zero 3 nw h.symm

end Graph
end FanoThreefolds.PanelE.GenusTwelveRecognition.Ordered
