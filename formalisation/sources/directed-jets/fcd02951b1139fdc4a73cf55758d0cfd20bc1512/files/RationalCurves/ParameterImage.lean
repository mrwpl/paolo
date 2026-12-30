import RationalCurves.ProperImage

/-! A nonconstant projective parameter gives a proper integral
one-dimensional closed subscheme with exactly the given image. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
set_option maxRecDepth 4200

open AffinePoint Extension
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r : ℕ}

namespace Data.Chart
variable (A : d.Chart n r)

namespace Parametrization
variable {A} (T : A.Parametrization)
variable [IsProper (overField K X)]

instance proper : IsProper T.φ := proper_parameter T.φ T.base_eq
instance properImage : IsProper T.φ.toImage := proper_onto T.φ T.base_eq
instance integralImage : IsIntegral T.φ.image := by
  letI : IsIntegral (ProjectiveLine K) := (ProjectiveLine.asSmoothProjectiveCurve K).isIntegral
  exact T.φ.isIntegral_image

def curve : IntegralCurve K X where
  carrier := T.φ.image
  ι := T.φ.imageι
  dim_eq_one := curve_dim T.φ T.base_eq T.moves

abbrev toCurve : ProjectiveLine K ⟶ T.curve.carrier := T.φ.toImage

theorem factors : T.toCurve ≫ T.curve.ι = T.φ := T.φ.toImage_imageι

theorem onto : Surjective T.toCurve := inferInstanceAs (Surjective T.φ.toImage)

theorem range : Set.range T.curve.ι = Set.range T.φ := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨a,rfl⟩ := T.onto.1 y
    exact ⟨a, by change T.φ a = (T.toCurve ≫ T.curve.ι) a; rw [T.factors]⟩
  · rintro ⟨a,rfl⟩
    exact ⟨T.toCurve a, by change (T.toCurve ≫ T.curve.ι) a = T.φ a; rw [T.factors]⟩

end Parametrization
end Data.Chart
end
end RationalCurves.Cone
