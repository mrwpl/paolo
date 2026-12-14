import DelPezzo.QuadricProductCharts
import DelPezzo.QuadricPointNormalization
import DelPezzo.QuadricPlaneIncidence

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

universe u

namespace DelPezzo.QuadricProduct

noncomputable section

variable (k : Type u) [Field k]

/-- The pair of coordinate points, on the actual product over the coefficient field. -/
def markedPoint : quadric k := chart k 0 0 (QuadricPlane.origin k)

private theorem constantCoeff_variableMap (i : Fin 2) :
    (constantCoeff : poly k 2 →+* k).comp (variableMap k i).toRingHom =
      (constantCoeff : poly k 1 →+* k) := by
  apply MvPolynomial.ringHom_ext <;> intro a <;> simp [variableMap]

private theorem projection_origin (i : Fin 2) : coordinateProjection k i (QuadricPlane.origin k) =
    (⟨RingHom.ker (constantCoeff : poly k 1 →+* k), RingHom.ker_isPrime _⟩ : affineLine k) := by
  apply PrimeSpectrum.ext
  change Ideal.comap (variableMap k i).toRingHom (RingHom.ker constantCoeff) = _
  rw [RingHom.comap_ker, constantCoeff_variableMap]

variable [IsAlgClosed k]

theorem markedPoint_fst : pullback.fst (structureMap k) (structureMap k) (markedPoint k) =
    QuadricPlane.lineOrigin k := by
  change (chart k 0 0 ≫ pullback.fst _ _) (QuadricPlane.origin k) = _
  rw [chart_fst, Scheme.Hom.comp_apply, projection_origin, QuadricPlane.chart_origin_eq_lineOrigin]

theorem markedPoint_snd : pullback.snd (structureMap k) (structureMap k) (markedPoint k) =
    QuadricPlane.lineOrigin k := by
  change (chart k 0 0 ≫ pullback.snd _ _) (QuadricPlane.origin k) = _
  rw [chart_snd, Scheme.Hom.comp_apply, projection_origin, QuadricPlane.chart_origin_eq_lineOrigin]

theorem markedPoint_mem_chart (i j : Fin 2) :
    markedPoint k ∈ Set.range (chart k i j) ↔ i = 0 ∧ j = 0 := by
  rw [range_chart]
  change pullback.fst (structureMap k) (structureMap k) (markedPoint k) ∈
      (QuadricCoordinates.chart k 1 i).opensRange ∧
    pullback.snd (structureMap k) (structureMap k) (markedPoint k) ∈
      (QuadricCoordinates.chart k 1 j).opensRange ↔ _
  rw [markedPoint_fst, markedPoint_snd, QuadricPlane.lineOrigin_mem_chart_iff,
    QuadricPlane.lineOrigin_mem_chart_iff]

theorem markedPoint_closed : IsClosed ({markedPoint k} : Set (quadric k)) := by
  let c := Spec.map (CommRingCat.ofHom (constantCoeff : poly k 2 →+* k))
  let σ := c ≫ chart k 0 0
  let l := structureMap k
  let s := pullback.fst l l ≫ l
  letI : IsProper l := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 1
  letI : LocallyOfFiniteType (pullback.fst l l) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType)
      (IsPullback.of_hasPullback l l).flip inferInstance
  have hs : σ ≫ s = 𝟙 _ := by
    change (c ≫ chart k 0 0) ≫ pullback.fst (structureMap k) (structureMap k) ≫
      projToSpecCoeff k 1 = _
    rw [Category.assoc, chart_fst_assoc, QuadricCoordinates.chart_toBase,
      coordinateProjection_toBase]
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show (constantCoeff : poly k 2 →+* k).comp (algebraMap k _) = RingHom.id k by
        ext a; simp [MvPolynomial.algebraMap_eq]]
    exact Spec.map_id _
  have h := (pointEquivClosedPoint s ⟨σ, hs⟩).2
  have hc : c (IsLocalRing.closedPoint k) = QuadricPlane.origin k := by
    apply PrimeSpectrum.ext
    change Ideal.comap constantCoeff (IsLocalRing.maximalIdeal k) = RingHom.ker _
    rw [IsLocalRing.maximalIdeal_eq_bot]
    rfl
  change IsClosed ({chart k 0 0 (c (IsLocalRing.closedPoint k))} : Set _) at h
  simpa only [hc, markedPoint] using h

/-- A closed product point is determined among *all* scheme points by its two projected
points. The fibre product argument uses the ground-field section representing the closed point. -/
theorem eq_closedPoint_iff_coordinates (p : quadric k) (hp : IsClosed ({p} : Set (quadric k)))
    (q : quadric k) : q = p ↔
      pullback.fst (structureMap k) (structureMap k) q =
        pullback.fst (structureMap k) (structureMap k) p ∧
      pullback.snd (structureMap k) (structureMap k) q =
        pullback.snd (structureMap k) (structureMap k) p := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  rintro ⟨h₀, h₁⟩
  obtain ⟨σ, hs, hσ⟩ := exists_quadric_section_at_closedPoint k p hp
  let S := Spec (.of k)
  let l := structureMap k
  let x := σ ≫ pullback.fst l l
  let y := σ ≫ pullback.snd l l
  have hc : pullback.fst l l ≫ l = pullback.snd l l ≫ l := pullback.condition
  have hx : 𝟙 S ≫ 𝟙 S = x ≫ l :=
    (Category.id_comp _).trans ((Category.assoc σ _ _).trans hs).symm
  have hy : 𝟙 S ≫ 𝟙 S = y ≫ l :=
    (Category.id_comp _).trans
      ((Category.assoc σ _ _).trans ((congrArg (σ ≫ ·) hc.symm).trans hs)).symm
  let m := pullback.map (𝟙 S) (𝟙 S) l l x y (𝟙 S) hx hy
  have hfg : pullback.fst (𝟙 S) (𝟙 S) = pullback.snd (𝟙 S) (𝟙 S) := by
    have h : pullback.fst (𝟙 S) (𝟙 S) ≫ 𝟙 S = pullback.snd (𝟙 S) (𝟙 S) ≫ 𝟙 S :=
      pullback.condition
    simpa only [Category.comp_id] using h
  have hm : m = pullback.fst (𝟙 S) (𝟙 S) ≫ σ := by
    apply pullback.hom_ext
    · simp [m, x]
    · simp [m, y, hfg]
  have hq : q ∈ Set.range m := by
    rw [show Set.range m = _ from Scheme.Pullback.range_map _ _ _ _ x y (𝟙 S) hx hy]
    exact ⟨⟨IsLocalRing.closedPoint k,
        (congrArg (fun z => pullback.fst l l z) (hσ (IsLocalRing.closedPoint k))).trans h₀.symm⟩,
      ⟨IsLocalRing.closedPoint k,
        (congrArg (fun z => pullback.snd l l z) (hσ (IsLocalRing.closedPoint k))).trans h₁.symm⟩⟩
  obtain ⟨w, rfl⟩ := hq
  rw [hm, Scheme.Hom.comp_apply]
  exact hσ _

end

end DelPezzo.QuadricProduct
