import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Pullbacks

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

namespace DelPezzo.QuadricAtlas

noncomputable section

private abbrev cover {X : Scheme.{u}} {ι : Type v} {A : ι → Scheme.{u}} (x : ∀ i, A i ⟶ X)
    [∀ i, IsOpenImmersion (x i)] (hx : ∀ p : X, ∃ i, p ∈ Set.range (x i)) :
    X.OpenCover.{v} where
  I₀ := ι
  X := A
  f := x
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨hx, fun _ => inferInstance⟩

/-- On each overlap of reduced affine charts a dense point determines a map into a separated
scheme. The field or affine scheme used for the test may be the same for every chart. -/
theorem exists_of_common_dense_chart_points {X Y T : Scheme.{u}} [Y.IsSeparated]
    {ι : Type v} {A : ι → Scheme.{u}} [∀ i, IsReduced (A i)]
    (x : ∀ i, A i ⟶ X) [∀ i, IsOpenImmersion (x i)]
    (hx : ∀ p : X, ∃ i, p ∈ Set.range (x i)) (y : ∀ i, A i ⟶ Y)
    (g : ∀ i, T ⟶ A i) [∀ i, IsDominant (g i)]
    (hX : ∀ i j, g i ≫ x i = g j ≫ x j) (hY : ∀ i j, g i ≫ y i = g j ≫ y j) :
    ∃ f : X ⟶ Y, ∀ i, x i ≫ f = y i := by
  let C := cover x hx
  have agree (i j : ι) :
      pullback.fst (x i) (x j) ≫ y i = pullback.snd (x i) (x j) ≫ y j := by
    let a := pullback.lift (g i) (g j) (hX i j)
    have hfst : a ≫ pullback.fst (x i) (x j) = g i := pullback.lift_fst _ _ _
    have hsnd : a ≫ pullback.snd (x i) (x j) = g j := pullback.lift_snd _ _ _
    letI : IsReduced (pullback (x i) (x j)) :=
      isReduced_of_isOpenImmersion (pullback.fst (x i) (x j))
    letI : IsDominant (a ≫ pullback.fst (x i) (x j)) := hfst ▸ inferInstance
    letI : IsDominant a := IsDominant.of_comp_of_isOpenImmersion a (pullback.fst _ _)
    apply ext_of_isDominant a
    rw [← Category.assoc, hfst, ← Category.assoc, hsnd, hY]
  exact ⟨C.glueMorphisms y agree, C.ι_glueMorphisms y agree⟩

/-- Matching affine charts with common dense test maps specify an isomorphism and its
restrictions to every chart. -/
theorem exists_iso_of_common_dense_chart_points {X Y T : Scheme.{u}} [X.IsSeparated]
    [Y.IsSeparated] {ι : Type v} {A : ι → Scheme.{u}} [∀ i, IsReduced (A i)]
    (x : ∀ i, A i ⟶ X) (y : ∀ i, A i ⟶ Y)
    [∀ i, IsOpenImmersion (x i)] [∀ i, IsOpenImmersion (y i)]
    (hx : ∀ p : X, ∃ i, p ∈ Set.range (x i)) (hy : ∀ p : Y, ∃ i, p ∈ Set.range (y i))
    (g : ∀ i, T ⟶ A i) [∀ i, IsDominant (g i)]
    (hX : ∀ i j, g i ≫ x i = g j ≫ x j) (hY : ∀ i j, g i ≫ y i = g j ≫ y j) :
    ∃ e : X ≅ Y, ∀ i, x i ≫ e.hom = y i := by
  obtain ⟨f, hf⟩ := exists_of_common_dense_chart_points x hx y g hX hY
  obtain ⟨r, hr⟩ := exists_of_common_dense_chart_points y hy x g hY hX
  refine ⟨⟨f, r, ?_, ?_⟩, hf⟩
  · apply (cover x hx).hom_ext
    intro i
    change x i ≫ f ≫ r = x i ≫ 𝟙 _
    rw [← Category.assoc, hf, hr, Category.comp_id]
  · apply (cover y hy).hom_ext
    intro i
    change y i ≫ r ≫ f = y i ≫ 𝟙 _
    rw [← Category.assoc, hr, hf, Category.comp_id]

end

end DelPezzo.QuadricAtlas
