import FanoThreefolds.NativeGenusNineConstructionGraphFamilies

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.GenusNine.Transversal

/-- Each of the eight primitive transversal opens is affine six-space over
the original field. Its six coordinates are the entries of the symmetric graph. Both
its structure map and its Grassmannian family are fixed. -/
theorem exists_affine_chart_iso (k : Type u) [Field k] (m : Fin 3 → Bool) :
    ∃ e : AffineSpace (ULift.{u} (Fin 6)) (Spec (.of k)) ≅ (openChart k m).toScheme,
      e.hom ≫ (openChart k m).ι ≫ (lagrangianIdeal k).subschemeι ≫ projToSpecCoeff k 13 =
        AffineSpace (ULift.{u} (Fin 6)) (Spec (.of k)) ↘ Spec (.of k) ∧
      e.hom ≫ (openChart k m).ι ≫ lagrangianToGrassmannian k =
        graphChart m (fun j => AffineSpace.coord (Spec (.of k)) (ULift.up j : ULift.{u} (Fin 6))) ≫
          Grassmannian.chart 3 6 (pivot m) := by
  let S := Spec (.of k)
  let A := AffineSpace (ULift.{u} (Fin 6)) S
  let U := openChart k m
  let v : Fin 6 → Γ(A, ⊤) := fun j => AffineSpace.coord S (ULift.up j)
  let base := (lagrangianIdeal k).subschemeι ≫ projToSpecCoeff k 13
  let gr := lagrangianToGrassmannian k
  let c := Grassmannian.chart 3 6 (pivot m)
  obtain ⟨p, pg, ps, po⟩ := graphLagrangian (A ↘ S) m v
  have within : Set.range p ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact (show x ∈ p ⁻¹ᵁ U from po.ge trivial)
  let a : A ⟶ U.toScheme := IsOpenImmersion.lift U.ι p within
  have ae : a ≫ U.ι = p := IsOpenImmersion.lift_fac _ _ _
  have as : a ≫ U.ι ≫ base = A ↘ S := by rw [← Category.assoc, ae]; exact ps
  have ag : a ≫ U.ι ≫ gr = graphChart m v ≫ c := by rw [← Category.assoc, ae]; exact pg
  obtain ⟨r, hr, _⟩ := unique_graph_coordinates m U.ι U.ι_preimage_self
  let i : U.toScheme ⟶ A := AffineSpace.homOfVector (U.ι ≫ base) (fun j => r j.down)
  have ir : (i.appTop ∘ v) = r := by
    funext j
    exact AffineSpace.homOfVector_appTop_coord _ _ (ULift.up j)
  have av : (a.appTop ∘ r) = v := by
    apply graph_family_injective m
    calc
      graphChart m (a.appTop ∘ r) ≫ c = a ≫ graphChart m r ≫ c := by rw [← graphChart_comp, Category.assoc]
      _ = a ≫ U.ι ≫ gr := congrArg (a ≫ ·) hr
      _ = _ := ag
  have ai : a ≫ i = 𝟙 A := by
    apply AffineSpace.hom_ext
    · simpa only [i, Category.assoc, AffineSpace.homOfVector_over, Category.id_comp] using as
    · intro j
      obtain ⟨j⟩ := j
      change a.appTop (i.appTop (AffineSpace.coord S (ULift.up j))) = _
      rw [show i.appTop (AffineSpace.coord S (ULift.up j)) = r j from
        AffineSpace.homOfVector_appTop_coord _ _ (ULift.up j)]
      exact (congrFun av j).trans (CommRingCat.id_apply _ _).symm
  have ia : i ≫ a = 𝟙 U.toScheme := by
    apply (cancel_mono U.ι).mp
    rw [Category.id_comp]
    apply primitive_family_ext
    · calc
        ((i ≫ a) ≫ U.ι) ≫ gr = i ≫ a ≫ U.ι ≫ gr := by simp only [Category.assoc]
        _ = i ≫ graphChart m v ≫ c := congrArg (i ≫ ·) ag
        _ = graphChart m r ≫ c := by rw [← Category.assoc, graphChart_comp, ir]
        _ = _ := hr
    · change ((i ≫ a) ≫ U.ι) ≫ base = U.ι ≫ base
      rw [Category.assoc, Category.assoc, as]
      exact AffineSpace.homOfVector_over _ _
  exact ⟨⟨a, i, ai, ia⟩, as, ag⟩

end FanoThreefolds.PanelE.GenusNine.Transversal
