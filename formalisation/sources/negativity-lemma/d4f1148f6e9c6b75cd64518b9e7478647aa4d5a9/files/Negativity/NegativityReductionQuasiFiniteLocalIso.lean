import Negativity.NegativityReductionOpenSaturation
import Negativity.SurfaceExceptionalRelativeNormalizationIso
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! At a quasi-finite point of a proper birational map to a normal target,
Zariski Main gives an open immersion into the relative normalization.
The latter is the target; separated open-section saturation then makes
the entire morphism an isomorphism above a neighborhood of the image. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem birational_isIso_near_quasiFinite_point
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian X]
    (hnormalX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (y : Y) (hy : f.QuasiFiniteAt y) :
    ∃ V : X.Opens, f.base y ∈ V ∧ IsIso (f ∣_ V) := by
  letI : IsIso f.fromNormalization :=
    birational_fromNormalization_isIso hnormalX f hf
  let Q : Y.Opens := f.quasiFiniteLocus
  haveI : Nonempty Q := ⟨⟨y, hy⟩⟩
  haveI : IsOpenImmersion (Q.ι ≫ f) := by
    have hfac : Q.ι ≫ f = (Q.ι ≫ f.toNormalization) ≫ f.fromNormalization := by
      rw [Category.assoc, f.toNormalization_fromNormalization]
    rw [hfac]
    infer_instance
  let V : X.Opens := (Q.ι ≫ f).opensRange
  have hyV : f.base y ∈ V := ⟨⟨y, hy⟩, rfl⟩
  exact ⟨V, hyV,
    isIso_morphismRestrict_to_opensRange_of_openImmersion_on_open f Q⟩

end Negativity
