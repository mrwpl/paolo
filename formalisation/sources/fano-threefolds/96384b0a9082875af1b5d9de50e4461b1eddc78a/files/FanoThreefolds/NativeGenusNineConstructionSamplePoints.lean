import FanoThreefolds.NativeGenusNineConstructionGraphFamilies

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.SectionsToProjectiveSpace
open Stacks.ProjectiveSpaceChartRatio

universe u
namespace FanoThreefolds.PanelE.GenusNine.Transversal

def sampleGraph {R : Type u} [CommRing R] (boundary : Bool) : Fin 6 → R :=
  if boundary then ![-2, 1, 1, -2, 1, -2] else ![1, 0, 0, 1, 0, 1]

/-- The first sample is [I|I]. On the opposite chart the boundary sample
is [3I-J|I], where J is the matrix of ones. Its proper principal minors
equal 2 or 3 and its determinant vanishes. -/
def sampleValues {R : Type u} [CommRing R] (boundary : Bool) : Fin 14 → R :=
  if boundary then ![0, 3, 3, 3, 3, 3, 3, 2, -1, -1, 2, -1, 2, 1]
  else ![1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1]

private theorem sample_integer_minors (b : Bool) (i : Fin 20) :
    Primitive.expand (sampleValues b : Fin 14 → ℤ) i =
      increasingMinors (graph (fun _ => b) (sampleGraph b)) i := by
  simp only [increasingMinors, minorAt, Matrix.det_fin_three, Matrix.submatrix_apply]
  revert b i
  decide

theorem sampleValues_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (b : Bool)
    (i : Fin 14) : φ (sampleValues b i) = sampleValues b i := by
  have two : φ 2 = 2 := map_natCast φ 2
  have three : φ 3 = 3 := map_natCast φ 3
  cases b <;> fin_cases i <;> simp [sampleValues, two, three]

private theorem sampleGraph_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (b : Bool) : φ ∘ (sampleGraph b : Fin 6 → R) = sampleGraph b := by
  have two : φ 2 = 2 := map_natCast φ 2
  funext i
  cases b <;> fin_cases i <;> simp [Function.comp_apply, sampleGraph, two]

theorem sample_exp (R : Type u) [CommRing R] (b : Bool) :
    Primitive.expand (R := R) (sampleValues b) =
      increasingMinors (graph (fun _ => b) (sampleGraph b)) := by
  let φ := Int.castRingHom R
  let m : Fin 3 → Bool := fun _ => b
  let M := graph m (sampleGraph b : Fin 6 → ℤ)
  have hm : M.map φ = graph m (sampleGraph b : Fin 6 → R) := by
    rw [show M.map φ = graph m (φ ∘ sampleGraph b) from graph_map φ m _, sampleGraph_map]
  funext i
  let c := Primitive.increasing i
  let s := orderedSlot (c 0) (c 1) (c 2)
  have hv : Primitive.expand (sampleValues b : Fin 14 → R) i =
      φ (Primitive.expand (sampleValues b : Fin 14 → ℤ) i) := by
    change (if s.1 then -(sampleValues b s.2 : R) else sampleValues b s.2) =
      φ (if s.1 then -(sampleValues b s.2 : ℤ) else sampleValues b s.2)
    cases s.1 <;> simp <;> exact (sampleValues_map φ b s.2).symm
  calc
    _ = φ (increasingMinors M i) := hv.trans (congrArg φ (sample_integer_minors b i))
    _ = increasingMinors (M.map φ) i := by
      rw [increasingMinors_eq_plucker, increasingMinors_eq_plucker, Grassmannian.plucker_map]
    _ = _ := congrArg (fun N => increasingMinors N i) hm

theorem sample_nonzero (k : Type u) [Field k] [CharZero k] (b : Bool) (m : Fin 3 → Bool)
    (h : b = true → chartIndex m ≠ 0) : (sampleValues b (chartIndex m) : k) ≠ 0 := by
  cases b with
  | false =>
    cases h0 : m 0 <;> cases h1 : m 1 <;> cases h2 : m 2 <;>
      norm_num [chartIndex, chosen, e, f, orderedSlot, increasingSlot, flipSlot,
        h0, h1, h2, sampleValues]
  | true =>
    have nz (i : Fin 14) (hi : i ≠ 0) : (sampleValues true i : k) ≠ 0 := by
      fin_cases i <;> first | exact False.elim (hi rfl) | norm_num [sampleValues]
    exact nz _ (h rfl)

theorem sample_morphism (k : Type u) [Field k] (b : Bool) :
    ∃ v : Spec (.of k) ⟶ (lagrangianIdeal k).subscheme,
      v ≫ (lagrangianIdeal k).subschemeι =
        Stacks.LinearSystemScheme.coordMor (𝟙 (Spec (.of k))) (sampleValues b)
          (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨13, rfl⟩)
            (show IsUnit (sampleValues b 13 : Γ(Spec (.of k), ⊤)) by cases b <;> exact isUnit_one)) := by
  let T := Spec (.of k)
  let q : Fin 14 → Γ(T, ⊤) := sampleValues b
  let m : Fin 3 → Bool := fun _ => b
  let a := graphChart (T := T) m (sampleGraph b)
  let span : Ideal.span (Set.range q) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨13, rfl⟩)
      (show IsUnit (q 13) by cases b <;> exact isUnit_one)
  have exp : Primitive.expand q = increasingMinors (familyMatrix (pivot m) a) := by
    rw [show familyMatrix (pivot m) a = graph m (sampleGraph b) from graphChart_matrix _ _]
    exact sample_exp _ b
  let p := Stacks.LinearSystemScheme.coordMor (𝟙 T) q span
  let g := a ≫ Grassmannian.chart 3 6 (pivot m)
  have vals : orderedValues q = Grassmannian.pluckerSections (k := 3) (n := 6) (pivot m) a :=
    funext fun t => ordered_minor _ _ exp ((Grassmannian.pluckerIndexEquiv 3 6).symm t)
  have tr : p ≫ toOrderedPlucker k = g ≫ Grassmannian.pluckerMap 3 6 := by
    change p ≫ _ = (a ≫ Grassmannian.chart 3 6 (pivot m)) ≫ _
    rw [Category.assoc, Grassmannian.chart_comp_pluckerMap, Grassmannian.comp_chartPluckerMap]
    exact (polynomialSections_ordered (baseRingHom (𝟙 T)) q span).trans
      (toProjectiveSpaceAtUniverse_congr vals _ _)
  exact ⟨(lagrangian_isPullback k).lift p g tr, (lagrangian_isPullback k).lift_fst p g tr⟩

theorem common_point (k : Type u) [Field k] [CharZero k] :
    ∃ x : (lagrangianIdeal k).subscheme, ∀ m : Fin 3 → Bool, x ∈ openChart k m := by
  obtain ⟨v, hv⟩ := sample_morphism k false
  let s : Spec (.of k) := Classical.choice inferInstance
  refine ⟨v s, ?_⟩
  intro m
  let φ := (Scheme.ΓSpecIso (.of k)).inv.hom
  have hu : IsUnit (sampleValues false (chartIndex m) : Γ(Spec (.of k), ⊤)) := by
    rw [← sampleValues_map φ]
    exact (isUnit_iff_ne_zero.mpr (sample_nonzero k false m (by simp))).map φ
  have htop : v ⁻¹ᵁ openChart k m = ⊤ := by
    rw [openChart, ← Scheme.Hom.comp_preimage, hv, Stacks.LinearSystemScheme.coordMor_preimage_basicOpen]
    exact Scheme.basicOpen_of_isUnit _ hu
  exact htop.ge (show s ∈ ⊤ from trivial)

end FanoThreefolds.PanelE.GenusNine.Transversal
