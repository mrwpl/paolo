import FanoThreefolds.APIDeformationRelationTarget
import FanoThreefolds.NativeDeformationExtensionData

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
namespace FanoThreefolds.PanelF.Claude20261208
open FanoThreefolds.PanelF.API20261208

/-- Finite extension along a rational point, with the actual fibre, for every
affine Noetherian base of a Fano family over the given field. -/
def FanoAffineExtensions (k : Type u) [Field k] : Prop :=
  ∀ {A : Type u} [CommRing A] [IsNoetherianRing A] {b : Spec (.of A) ⟶ Spec (.of k)}
    (D : FanoFamily _ b) (φ : A →+* k), Function.Surjective φ →
    Spec.map (CommRingCat.ofHom φ) ≫ b = 𝟙 _ → FinitePicardExtensionsAt D.f φ

end FanoThreefolds.PanelF.Claude20261208
