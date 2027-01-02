import RationalCurves.JetAlgebra.GlobalJetAlgebra
import MiyaokaMori.AlgebraicGeometry.Morphisms.SectionOfSeparatedIsClosedImmersion
import MiyaokaMori.Paper.S2WeightedJets.Charts.JetAlgebraLocallyWeightedPolynomial

/-! The actual global jet algebra is locally weighted polynomial.
The based section factors through the base change of the punctured cone,
which is smooth of the required relative dimension. The pinned chart theorem
then applies to this particular global algebra, without a smoothness oracle.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)

instance fullConeSection_closed : IsClosedImmersion (fullConeSection X C f) :=
  IsClosedImmersion.of_section _ _ (fullConeSection_over X C f)

def fullPuncturedCone : Over C.toScheme :=
  Over.mk (pullback.snd (Cone.π₁ (fullJetData X).equations) f)

def fullPuncturedInclusion : (fullPuncturedCone X C f).left ⟶ (fullTwistedCone X C f).left :=
  pullback.map (Cone.π₁ (fullJetData X).equations) f
    (Cone.Z (fullJetData X).equations).hom f
    (Cone.puncture (fullJetData X).equations).ι (𝟙 _) (𝟙 _)
    (by simpa using Cone.over_X (fullJetData X).equations) (by simp)

instance fullPuncturedInclusion_open : IsOpenImmersion (fullPuncturedInclusion X C f) := by
  unfold fullPuncturedInclusion
  infer_instance

theorem fullPuncturedInclusion_over :
    fullPuncturedInclusion X C f ≫ (fullTwistedCone X C f).hom = (fullPuncturedCone X C f).hom := by
  simp [fullPuncturedInclusion, fullTwistedCone, fullPuncturedCone]

def fullPuncturedSection : C.toScheme ⟶ (fullPuncturedCone X C f).left :=
  pullback.lift (f ≫ Cone.seed (fullJetData X).equations) (𝟙 C.toScheme)
    (by rw [Category.assoc, Cone.seed_left]; simp)

theorem fullPuncturedSection_comp :
    fullPuncturedSection X C f ≫ fullPuncturedInclusion X C f = fullConeSection X C f := by
  apply pullback.hom_ext <;>
    simp [fullPuncturedSection, fullPuncturedInclusion, fullConeSection, Category.assoc,
      Cone.seed_tuple]

def fullConeSmoothOpen : (fullTwistedCone X C f).left.Opens :=
  (fullPuncturedInclusion X C f).opensRange

theorem fullConeSection_mem_smoothOpen (c : C.toScheme) :
    fullConeSection X C f c ∈ fullConeSmoothOpen X C f := by
  change ∃ w, fullPuncturedInclusion X C f w = fullConeSection X C f c
  refine ⟨fullPuncturedSection X C f c, ?_⟩
  exact congrArg (fun φ : C.toScheme ⟶ (fullTwistedCone X C f).left => φ c)
    (fullPuncturedSection_comp X C f)

local instance : Smooth (Cone.overField K X.toScheme) := X.smooth
local instance : SmoothOfRelativeDimension (fullJetDimension X) (Cone.overField K X.toScheme) :=
  smooth_dimension _

instance fullConeSmoothOpen_smooth : SmoothOfRelativeDimension (fullJetDimension X + 1)
    ((fullConeSmoothOpen X C f).ι ≫ (fullTwistedCone X C f).hom) := by
  have := Cone.relative_smooth (fullJetData X).equations (fullJetDimension X)
  have : SmoothOfRelativeDimension (fullJetDimension X + 1) (fullPuncturedCone X C f).hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (fullJetDimension X + 1)).of_isPullback
      (IsPullback.of_hasPullback _ _) inferInstance
  change SmoothOfRelativeDimension (fullJetDimension X + 1)
    ((fullPuncturedInclusion X C f).opensRange.ι ≫ (fullTwistedCone X C f).hom)
  rw [← Scheme.Hom.isoOpensRange_inv_comp, Category.assoc, fullPuncturedInclusion_over]
  rw [MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension (fullJetDimension X + 1))]
  assumption

theorem fullJetAlgebra_locallyWeightedPolynomial (k : ℕ) :
    (fullJetAlgebra X C f k).IsLocallyWeightedPolynomial
      (fun iq : ULift.{u} (Fin (fullJetDimension X + 1) × Fin k) => (iq.down.2 : ℕ) + 1)
      (fun _ => Nat.succ_pos _) :=
  jetGradedAlgebra_isLocallyWeightedPolynomial (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) (fullConeSmoothOpen X C f) (fullConeSection_mem_smoothOpen X C f)
    (fullJetDimension X) k

end
end RationalCurves.JetAlgebra
