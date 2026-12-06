import DelPezzo.QuadricCoordinates
import Mathlib.AlgebraicGeometry.PullbackCarrier
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace DelPezzo.QuadricProduct

noncomputable section

variable (k : Type u) [CommRing k]

abbrev line : Scheme.{u} := AlgebraicGeometry.Proj (polyGrading k 1)
abbrev structureMap := projToSpecCoeff k 1
abbrev quadric : Scheme.{u} := pullback (structureMap k) (structureMap k)
abbrev poly (n : ℕ) := MvPolynomial (Fin n) k
abbrev plane := Spec (.of (poly k 2))
abbrev affineLine := Spec (.of (poly k 1))

def variableMap (i : Fin 2) : poly k 1 →ₐ[k] poly k 2 := aeval (fun _ => X i)
def coordinateProjection (i : Fin 2) : plane k ⟶ affineLine k :=
  Spec.map (CommRingCat.ofHom (variableMap k i).toRingHom)

@[reassoc] theorem coordinateProjection_toBase (i : Fin 2) :
    coordinateProjection k i ≫ Spec.map (CommRingCat.ofHom (algebraMap k (poly k 1))) =
      Spec.map (CommRingCat.ofHom (algebraMap k (poly k 2))) := by
  unfold coordinateProjection
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => (variableMap k i).commutes a))

private abbrev baseRing : CommRingCat.of k ⟶ CommRingCat.of (poly k 1) :=
  CommRingCat.ofHom (algebraMap k (poly k 1))

private abbrev inc (i : Fin 2) : CommRingCat.of (poly k 1) ⟶ CommRingCat.of (poly k 2) :=
  CommRingCat.ofHom (variableMap k i).toRingHom

private theorem coordinatePushout :
    IsPushout (baseRing k) (baseRing k) (inc k 0) (inc k 1) := by
  have w : baseRing k ≫ inc k 0 = baseRing k ≫ inc k 1 := by
    apply CommRingCat.hom_ext
    ext1 a
    change variableMap k 0 (algebraMap k (poly k 1) a) = variableMap k 1 (algebraMap k _ a)
    simp
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s => CommRingCat.ofHom (eval₂Hom (s.inl.hom.comp C)
      ![s.inl.hom (X 0), s.inr.hom (X 0)])) ?_ ?_ ?_⟩⟩
  · intro s
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      change (eval₂Hom _ _) (variableMap k 0 (C a)) = _
      simp [variableMap]
    · intro j
      fin_cases j
      change (eval₂Hom _ _) (variableMap k 0 (X 0)) = _
      simp [variableMap]
  · intro s
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      change (eval₂Hom _ _) (variableMap k 1 (C a)) = _
      simpa [variableMap] using congrArg (fun f => CommRingCat.Hom.hom f a) s.condition
    · intro j
      fin_cases j
      change (eval₂Hom _ _) (variableMap k 1 (X 0)) = _
      simp [variableMap]
  · intro s m h₀ h₁
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      have h := congrArg (fun f => CommRingCat.Hom.hom f (C a)) h₀
      simpa [inc, variableMap, CommRingCat.hom_comp] using h
    · intro j
      fin_cases j
      · have h := congrArg (fun f => CommRingCat.Hom.hom f (X 0)) h₀
        simpa [inc, variableMap, CommRingCat.hom_comp] using h
      · have h := congrArg (fun f => CommRingCat.Hom.hom f (X 0)) h₁
        simpa [inc, variableMap, CommRingCat.hom_comp] using h

theorem coordinatePullback : IsPullback (coordinateProjection k 0) (coordinateProjection k 1)
    (Spec.map (baseRing k)) (Spec.map (baseRing k)) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (coordinatePushout k)

private def chartPairMap (i j : Fin 2) :
    pullback (Spec.map (baseRing k)) (Spec.map (baseRing k)) ⟶ quadric k :=
  pullback.map _ _ _ _ (QuadricCoordinates.chart k 1 i) (QuadricCoordinates.chart k 1 j) (𝟙 _)
    ((Category.comp_id _).trans (QuadricCoordinates.chart_toBase k 1 i).symm)
    ((Category.comp_id _).trans (QuadricCoordinates.chart_toBase k 1 j).symm)

private instance (i j : Fin 2) : IsOpenImmersion (chartPairMap k i j) :=
  MorphismProperty.pullbackMap (P := @IsOpenImmersion) inferInstance inferInstance
    (QuadricCoordinates.chart_toBase k 1 i).symm (QuadricCoordinates.chart_toBase k 1 j).symm

/-- The four explicit affine-plane charts of the actual split quadric. -/
def chart (i j : Fin 2) : plane k ⟶ quadric k :=
  (coordinatePullback k).isoPullback.hom ≫ chartPairMap k i j

instance (i j : Fin 2) : IsOpenImmersion (chart k i j) := by
  unfold chart
  infer_instance

@[reassoc] theorem chart_fst (i j : Fin 2) :
    chart k i j ≫ pullback.fst _ _ = coordinateProjection k 0 ≫ QuadricCoordinates.chart k 1 i := by
  have h : chartPairMap k i j ≫ pullback.fst _ _ = pullback.fst _ _ ≫ _ := pullback.lift_fst _ _ _
  unfold chart
  rw [Category.assoc, h, ← Category.assoc, IsPullback.isoPullback_hom_fst]

@[reassoc] theorem chart_snd (i j : Fin 2) :
    chart k i j ≫ pullback.snd _ _ = coordinateProjection k 1 ≫ QuadricCoordinates.chart k 1 j := by
  have h : chartPairMap k i j ≫ pullback.snd _ _ = pullback.snd _ _ ≫ _ := pullback.lift_snd _ _ _
  unfold chart
  rw [Category.assoc, h, ← Category.assoc, IsPullback.isoPullback_hom_snd]

theorem range_chart (i j : Fin 2) :
    Set.range (chart k i j) = pullback.fst (structureMap k) (structureMap k) ⁻¹'
      Set.range (QuadricCoordinates.chart k 1 i) ∩
      pullback.snd (structureMap k) (structureMap k) ⁻¹' Set.range (QuadricCoordinates.chart k 1 j) := by
  change Set.range (chartPairMap k i j ∘ (coordinatePullback k).isoPullback.hom) = _
  have hsurj : Function.Surjective (coordinatePullback k).isoPullback.hom :=
    (coordinatePullback k).isoPullback.hom.homeomorph.surjective
  rw [Set.range_comp, hsurj.range_eq, Set.image_univ]
  exact Scheme.Pullback.range_map (Spec.map (baseRing k)) (Spec.map (baseRing k))
    (structureMap k) (structureMap k) (QuadricCoordinates.chart k 1 i)
    (QuadricCoordinates.chart k 1 j) (𝟙 _)
    ((Category.comp_id _).trans (QuadricCoordinates.chart_toBase k 1 i).symm)
    ((Category.comp_id _).trans (QuadricCoordinates.chart_toBase k 1 j).symm)

theorem chart_cover (q : quadric k) : ∃ i j : Fin 2, q ∈ Set.range (chart k i j) := by
  have lineCover (x : line k) : ∃ i : Fin 2, x ∈ Set.range (QuadricCoordinates.chart k 1 i) := by
    have hx : x ∈ ⨆ i : Fin 2, (QuadricCoordinates.chart k 1 i).opensRange := by
      simp only [QuadricCoordinates.chart_opensRange,
        Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top]
      trivial
    exact TopologicalSpace.Opens.mem_iSup.mp hx
  obtain ⟨i, hi⟩ := lineCover (pullback.fst (structureMap k) (structureMap k) q)
  obtain ⟨j, hj⟩ := lineCover (pullback.snd (structureMap k) (structureMap k) q)
  exact ⟨i, j, (range_chart k i j) ▸ ⟨hi, hj⟩⟩

end

end DelPezzo.QuadricProduct
