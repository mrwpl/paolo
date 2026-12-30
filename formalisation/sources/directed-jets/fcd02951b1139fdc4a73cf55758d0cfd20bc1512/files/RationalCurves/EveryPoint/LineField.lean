import RationalCurves.DominantReader
import RationalCurves.RationalImageField
import RationalCurves.EveryPoint.BaseUniformizer

/-! Embed the line's function field into K(t) with its prescribed
constants. The scalar calculation is performed on the actual affine chart. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
open scoped AlgebraicGeometry
universe u
namespace RationalCurves
open Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4600

namespace EveryPoint
open AffinePoint Data.Chart Extension

variable (K : Type u) [Field K]

theorem specPoint {R : Type u} [CommRing R] (l : K →+* R) :
    point (isAffineOpen_top (Spec (CommRingCat.of K)))
        (l.comp (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom) =
      Spec.map (CommRingCat.ofHom l) := by
  rw [← change_ring,point,IsAffineOpen.fromSpec_top]
  change Spec.map _ ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).hom ≫ _ = _
  rw [SpecMap_ΓSpecIso_hom]
  erw [(Spec (CommRingCat.of K)).isoSpec.hom_inv_id,Category.comp_id]

theorem read_chart (ha : ⊤ ≤ chart K ⁻¹ᵁ (chart K).opensRange) :
    (read (chart K) ha).comp (fieldOn K (chart K).opensRange) = Polynomial.C := by
  let X := ProjectiveLine K
  let a := isAffineOpen_opensRange (chart K)
  have e : point a (read (chart K) ha) ≫ overField K X =
      Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) := by
    rw [point_read]
    exact chart_over K
  rw [along _ _ (isAffineOpen_top _) le_top,← specPoint K] at e
  have eq := point_inj (isAffineOpen_top _) e
  rw [fieldOn,← RingHom.comp_assoc,eq,RingHom.comp_assoc]
  apply RingHom.ext
  intro c
  exact congrArg Polynomial.C
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of K)).inv_hom_id c)

local instance line_integral : IsIntegral (ProjectiveLine K) :=
  (ProjectiveLine.asSmoothProjectiveCurve K).isIntegral

theorem line_field :
    ∃ k : (ProjectiveLine K).functionField →+* RatFunc K,
      ∀ c : K, k (constantsAt K (ProjectiveLine K) c) = algebraMap K (RatFunc K) c := by
  let A := (chart K).opensRange
  have hA : IsAffineOpen A := isAffineOpen_opensRange _
  have : Nonempty (Line K) := inferInstanceAs (Nonempty (PrimeSpectrum (Polynomial K)))
  have : Nonempty A := ⟨⟨chart K (Classical.arbitrary (Line K)),_,rfl⟩⟩
  have : IsDominant (chart K) :=
    ⟨(chart K).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have ha : ⊤ ≤ chart K ⁻¹ᵁ A := fun x _ => ⟨x,rfl⟩
  let l := (algebraMap (Polynomial K) (RatFunc K)).comp (read (chart K) ha)
  have hl : Function.Injective l :=
    (IsFractionRing.injective _ _).comp (dominant_read hA (chart K) ha)
  have := functionField_isFractionRing_of_isAffineOpen (ProjectiveLine K) A hA
  refine ⟨IsFractionRing.lift hl,fun c => ?_⟩
  rw [← constants_on A]
  change IsFractionRing.lift hl (algebraMap Γ(ProjectiveLine K,A) _
    (fieldOn K A c)) = _
  rw [IsFractionRing.lift_algebraMap]
  change algebraMap (Polynomial K) (RatFunc K)
    (((read (chart K) ha).comp (fieldOn K A)) c) = _
  rw [read_chart]
  exact (IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K) c).symm

end EveryPoint
end
end RationalCurves
