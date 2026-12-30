import RationalCurves.VerticalField
import RationalCurves.UnitPullback
import RationalCurves.AdaptedJetFields

/-! Evaluate the actual inclusion from the sequence on the regular
open in ambient coordinates. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open MiyaokaMori.DualPullback
universe u
namespace RationalCurves.Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3000

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  {N δ : ℕ} {e : ProjectiveEmbedding K X N} (E : EmbeddingEquations K e δ)
  [Smooth (overField K X)] {V : X.Modules} (i : V ⟶ Tangent.fields (overField K X))

variable (U : X.Opens) {W : (punctured E).Opens} {A : U.toScheme.Opens}

theorem inclusion_as_pull :
    radialInclusion E i U = (pullbackUnitIso (U.ι ≫ seed E)).inv ≫
      (Scheme.Modules.pullback (U.ι ≫ seed E)).map (above E i).i := by
  change _ = _ ≫ (Scheme.Modules.pullback (U.ι ≫ seed E)).map
       ((radialLine E i).inv ≫ kernel.ι (projection E i))
  rw [Functor.map_comp]
  rfl

def sectionAxis (A : U.toScheme.Opens) : Γ(extension E i U,A) :=
  Scheme.Modules.Hom.app (radialInclusion E i U) A (1 : Γ(U.toScheme,A))

theorem sectionAxis_pull (h : A ≤ (U.ι ≫ seed E) ⁻¹ᵁ W) :
    sectionAxis E i U A =
      pullbackSectionsOn (U.ι ≫ seed E) _ W A h (axis E i W) := by
  rw [sectionAxis,inclusion_as_pull,Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply,Tangent.pull_one _ h,Tangent.pull_map]
  rfl

open EtaleChart.Coordinates

theorem sectionAxis_value [Smooth (π₁ E)]
    (h : A ≤ (U.ι ≫ seed E) ⁻¹ᵁ W) (w : Γ(punctured E,W)) :
    letI := isLocallyFree_omega_of_smooth (π₁ E)
    letI := Omega_isFiniteType (π₁ E)
    probe (toFields E i) (U.ι ≫ seed E) h (Tangent.d (π₁ E) w) (sectionAxis E i U A) =
      (U.ι ≫ seed E).appLE W A h (Pfaffian.pair (toFields E i) (Tangent.d (π₁ E) w)
        (axis E i W)) := by
  have := isLocallyFree_omega_of_smooth (π₁ E)
  have := Omega_isFiniteType (π₁ E)
  rw [sectionAxis_pull E i U h]
  exact probe_value _ _ _ _


end
end RationalCurves.Cone
