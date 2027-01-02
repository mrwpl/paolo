import RationalCurves.ParameterChart
import RationalCurves.ProperExtension

/-! Extend a morphism from a polynomial principal open on the
parameter line, with the specified K-structure on the nose. -/
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Extension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 3200

variable {K : Type u} [Field K] (p : Polynomial K)
    {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of K))] [IsProper (Y ↘ Spec (CommRingCat.of K))]

theorem parameter (hp : p ≠ 0) (g : patch p ⟶ Y)
    (hg : g ≫ Y ↘ Spec (CommRingCat.of K) = Spec.map (CommRingCat.ofHom (scalars p))) :
    ∃ φ : ProjectiveLine K ⟶ Y, inclusion p ≫ φ = g ∧
      φ ≫ Y ↘ Spec (CommRingCat.of K) = ProjectiveLine K ↘ Spec (CommRingCat.of K) := by
  have : IsDomain (Localization.Away p) := Localization.Away.isDomain hp
  have : Nonempty (patch p) := inferInstanceAs (Nonempty (PrimeSpectrum (Localization.Away p)))
  exact extends_from_open (inclusion p) g (hg.trans (inclusion_over p).symm)

end
end RationalCurves.Extension
