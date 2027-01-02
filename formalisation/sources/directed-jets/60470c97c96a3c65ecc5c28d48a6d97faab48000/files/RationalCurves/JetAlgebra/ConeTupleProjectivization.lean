import RationalCurves.ConePointScale
import RationalCurves.ConePoints
import MiyaokaMori.AlgebraicGeometry.Modules.Pullback.ConeMorphismScaleOfCoordinatesHelpers
import MiyaokaMori.AlgebraicGeometry.Modules.Pullback.SectionPullbackNotZeroAt
import MiyaokaMori.Paper.S3PositiveLine.Realization.ProjectivizationMinors

/-! Actual cone coordinates under arbitrary base change. The pulled-back
tuple represents the second projective projection. Its transport into the
pullback of the original line is exactly the tuple of total-space entries. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {K : Type u} [Field K] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of K))] {N δ : ℕ}
  {e : ProjectiveEmbedding K X N} (E : EmbeddingEquations K e δ)
  {S : Scheme.{u}} (g : S ⟶ X) (h : S ⟶ Cone.punctured E)
  (hg : h ≫ Cone.parameter E = g)

def conePullbackLineIso :
    (Scheme.Modules.pullback h).obj (Cone.fibreLine E) ≅
      (Scheme.Modules.pullback g).obj (Cone.M e) :=
  (pullbackComp h (Cone.parameter E)).app (Cone.M e) ≪≫ (pullbackCongr hg).app (Cone.M e)

def conePullbackTotalMap : Over.mk g ⟶ Cone.tot (Cone.M e) N :=
  Over.homMk (h ≫ Cone.embed E) (by
    rw [Category.assoc,Cone.embed_over,← Cone.parameter_left]
    exact hg)

theorem conePullbackLineIso_coordinate (i : Fin (N+1)) :
    (conePullbackLineIso E g h hg).hom.app ⊤
      (sectionPullbackAlong h (Cone.tupleSection E i)) =
        Cone.entry (Cone.M e) g (conePullbackTotalMap E g h hg) i := by
  let m := puncturedConeToProduct.toTot e E (Cone.M e) E.deg_pos
  have em : (Over.homMk h hg : Over.mk g ⟶ Over.mk (Cone.parameter E)) ≫ m =
      conePullbackTotalMap E g h hg := Over.OverMorphism.ext rfl
  have he := Scheme.totalSpaceHomEquiv_naturality_coordinate_of_eq
    (fun _ : Fin (N+1) => Cone.M e) (Over.mk (Cone.parameter E)) h g hg m i
  change Cone.entry (Cone.M e) g
    ((Over.homMk h hg : Over.mk g ⟶ Over.mk (Cone.parameter E)) ≫ m) i =
    (conePullbackLineIso E g h hg).hom.app ⊤
      (sectionPullbackAlong h (Cone.tupleSection E i)) at he
  rw [em] at he
  exact he.symm

theorem cone_tuple_pullback_projectivizes [S.Over (Spec (CommRingCat.of K))]
    (hf : h ≫ Cone.parameter E ≫ Cone.overField K X = S ↘ Spec (CommRingCat.of K)) :
    ∃ hp : ∀ s : S, ∃ i, ¬ IsZeroAt (sectionPullbackAlong h (Cone.tupleSection E i)) s,
      h ≫ Cone.π₂ E ≫ e.emb =
        projectivizationMorphism (k := K) ((Scheme.Modules.pullback h).obj (Cone.fibreLine E))
          (fun i => sectionPullbackAlong h (Cone.tupleSection E i)) hp := by
  letI := puncturedConeToProduct.overK e E (Cone.M e) E.deg_pos
  letI : h.IsOver (Spec (CommRingCat.of K)) := ⟨hf⟩
  have hp : ∀ s : S, ∃ i, ¬ IsZeroAt (sectionPullbackAlong h (Cone.tupleSection E i)) s := by
    intro s
    obtain ⟨i,hi⟩ := Cone.tuple_nonvanishing E (h s)
    exact ⟨i,not_isZeroAt_sectionPullbackAlong h (Cone.fibreLine E) (Cone.tupleSection E i) s hi⟩
  refine ⟨hp,?_⟩
  rw [Cone.projectivize_tuple]
  exact projectivizationMorphism_pullback h (Cone.fibreLine E) (Cone.tupleSection E)
    (Cone.tuple_nonvanishing E) hp

end
end RationalCurves.JetAlgebra
