import FanoThreefolds.NativeGenusNineConstructionNormalizedFamilies
import FanoThreefolds.NativeGenusNineConstructionTransversal

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.GenusNine.Transversal

theorem graph_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (m : Fin 3 → Bool) (q : Fin 6 → R) :
    (graph m q).map φ = graph m (φ ∘ q) := by
  ext i j
  simp only [Matrix.map_apply, graph, block, Function.comp_apply]
  split_ifs <;> simp

noncomputable def graphChart {T : Scheme.{u}} (m : Fin 3 → Bool) (q : Fin 6 → Γ(T, ⊤)) :
    T ⟶ QuotientChart (pivot m) :=
  (AffineSpace.toSpecMvPolyIntEquiv _).symm
    (fun z : Grassmannian.ChartIndex.{u} (k := 3) (n := 6) (pivot m) =>
      graph m q z.down.2 z.down.1.val)

theorem graphChart_matrix {T : Scheme.{u}} (m : Fin 3 → Bool) (q : Fin 6 → Γ(T, ⊤)) :
    familyMatrix (pivot m) (graphChart m q) = graph m q := by
  classical
  unfold familyMatrix graphChart
  rw [Equiv.apply_symm_apply]
  funext i j
  by_cases h : j ∈ Set.range (pivot m)
  · obtain ⟨l, rfl⟩ := h
    exact (Grassmannian.chartMatrix_apply_self (k := 3) (n := 6) (pivot m)
      (fun z : Grassmannian.ChartIndex.{u} (k := 3) (n := 6) (pivot m) =>
        graph m q z.down.2 z.down.1.val) i l).trans (graph_chosen m q i l).symm
  · exact Grassmannian.chartMatrix_apply_of_notMem (k := 3) (n := 6) (pivot m) _ i h

theorem familyMatrix_injective {T : Scheme.{u}} (v : Column) :
    Function.Injective (familyMatrix (T := T) v) := by
  intro a b h
  apply (AffineSpace.toSpecMvPolyIntEquiv _).injective
  funext z
  obtain ⟨⟨⟨j, hj⟩, i⟩⟩ := z
  have eqv := congrArg (fun M : Matrix (Fin 3) (Fin 6) Γ(T, ⊤) => M i j) h
  simpa only [familyMatrix, Grassmannian.chartMatrix_apply_of_notMem (k := 3) (n := 6) _ _ _ hj] using eqv

theorem familyMatrix_comp {V T : Scheme.{u}} (v : Column) (b : V ⟶ T)
    (a : T ⟶ QuotientChart v) :
    familyMatrix v (b ≫ a) = (familyMatrix v a).map b.appTop.hom :=
  Grassmannian.chartMatrix_map (k := 3) (n := 6) v b.appTop.hom (AffineSpace.toSpecMvPolyIntEquiv _ a)

theorem graphChart_comp {V T : Scheme.{u}} (m : Fin 3 → Bool) (b : V ⟶ T) (q : Fin 6 → Γ(T, ⊤)) :
    b ≫ graphChart m q = graphChart m (b.appTop ∘ q) := by
  apply familyMatrix_injective (pivot m)
  rw [familyMatrix_comp, graphChart_matrix, graphChart_matrix]
  exact graph_map b.appTop.hom m q

theorem graph_family_injective {T : Scheme.{u}} (m : Fin 3 → Bool) :
    Function.Injective (fun q : Fin 6 → Γ(T, ⊤) => graphChart m q ≫ Grassmannian.chart 3 6 (pivot m)) := by
  intro a b h
  have same := (cancel_mono (Grassmannian.chart 3 6 (pivot m))).mp h
  have mat := congrArg (familyMatrix (pivot m)) same
  rw [graphChart_matrix, graphChart_matrix] at mat
  simpa only [entries_graph, upper_block] using congrArg (fun M => upper (entries m M)) mat

noncomputable def openChart (k : Type u) [Field k] (m : Fin 3 → Bool) : (lagrangianIdeal k).subscheme.Opens :=
  (lagrangianIdeal k).subschemeι ⁻¹ᵁ Proj.basicOpen (polyGrading k 13) (X (chartIndex m))

theorem graphLagrangian {k : Type u} [Field k] {T : Scheme.{u}} (s : T ⟶ Spec (.of k))
    (m : Fin 3 → Bool) (q : Fin 6 → Γ(T, ⊤)) :
    ∃ a : T ⟶ (lagrangianIdeal k).subscheme,
      a ≫ lagrangianToGrassmannian k = graphChart m q ≫ Grassmannian.chart 3 6 (pivot m) ∧
      a ≫ (lagrangianIdeal k).subschemeι ≫ projToSpecCoeff k 13 = s ∧
      a ⁻¹ᵁ openChart k m = ⊤ := by
  have h (i j : Fin 3) : symplecticRowPair (familyMatrix (pivot m) (graphChart m q)) i j = 0 := by
    rw [graphChart_matrix]
    exact graph_isotropic m q i j
  obtain ⟨a, hg, hs, ht⟩ := factors_isotropic_family s (pivot m) (graphChart m q) (h 0 1) (h 0 2) (h 1 2)
  refine ⟨a, hg, hs, ?_⟩
  simpa only [openChart, Scheme.Hom.comp_preimage] using ht (chartIndex m) (positive_pivot m)

theorem expand_of_ordered_family {T : Scheme.{u}} (v : Column) (a : T ⟶ QuotientChart v)
    (q : Fin 14 → Γ(T, ⊤))
    (ho : orderedValues q = Grassmannian.pluckerSections (k := 3) (n := 6) v a) :
    Primitive.expand q = increasingMinors (familyMatrix v a) := by
  funext i
  let t := (Grassmannian.pluckerIndexEquiv 3 6) (Primitive.increasing i)
  have left : orderedValues q t = Primitive.expand q i := by
    simp only [t, orderedValues, Equiv.symm_apply_apply, Primitive.expand, signedValue]
  have right : Grassmannian.pluckerSections (k := 3) (n := 6) v a t =
      Grassmannian.plucker (familyMatrix v a) (Primitive.increasing i) := by
    simp only [t, Grassmannian.pluckerSections, Equiv.symm_apply_apply, familyMatrix]
  exact left.symm.trans ((congrFun ho t).trans
    (right.trans (increasingMinors_eq_plucker (familyMatrix v a) i).symm))

theorem unique_graph_coordinates {k : Type u} [Field k] {T : Scheme.{u}} (m : Fin 3 → Bool)
    (a : T ⟶ (lagrangianIdeal k).subscheme) (ha : a ⁻¹ᵁ openChart k m = ⊤) :
    ∃! q : Fin 6 → Γ(T, ⊤),
      graphChart m q ≫ Grassmannian.chart 3 6 (pivot m) = a ≫ lagrangianToGrassmannian k := by
  have ht : (a ≫ (lagrangianIdeal k).subschemeι) ⁻¹ᵁ
      Proj.basicOpen (polyGrading k 13) (X (chartIndex m)) = ⊤ := by
    simpa only [Scheme.Hom.comp_preimage, openChart] using ha
  obtain ⟨g, hg, sections⟩ := recover_quotient_chart_at a (chartIndex m) (pivot m) (positive_pivot m) ht
  let M := familyMatrix (pivot m) g
  let p := Stacks.LinearSystemScheme.chartCoords (a ≫ (lagrangianIdeal k).subschemeι) (chartIndex m) ht
  have hp : ∀ i j : Fin 3, M i (chosen m j) = if i = j then 1 else 0 :=
    Grassmannian.chartMatrix_apply_self (k := 3) (n := 6) (pivot m) (AffineSpace.toSpecMvPolyIntEquiv _ g)
  have exp : Primitive.expand p = increasingMinors M :=
    expand_of_ordered_family (pivot m) g p sections
  obtain ⟨h01, h02, h12⟩ := (normalized_primitive_iff_isotropic M (pivot m) hp).1 ⟨p, exp⟩
  have hframe : graphChart m (upper (entries m M)) = g := by
    apply familyMatrix_injective (pivot m)
    rw [graphChart_matrix]
    exact recover m M hp h01 h02 h12
  have fac := (congrArg (· ≫ Grassmannian.chart 3 6 (pivot m)) hframe).trans hg
  exact ⟨upper (entries m M), fac, fun q hq => graph_family_injective m (hq.trans fac.symm)⟩

end FanoThreefolds.PanelE.GenusNine.Transversal
