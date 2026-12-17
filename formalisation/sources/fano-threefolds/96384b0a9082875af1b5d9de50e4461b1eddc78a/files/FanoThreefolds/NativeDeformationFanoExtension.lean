import FanoThreefolds.NativeDeformationFanoH2
import FanoThreefolds.NativeDeformationAffineFibreExtension
import FanoThreefolds.NativeDeformationExtensionData

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
namespace FanoThreefolds.PanelF.Claude20261208
open FanoThreefolds.PanelF.API20261208

/-- A rational fibre of a supplied Fano family has the stated finite extension
property for its integral Picard classes, over the original field. -/
theorem finite_picard_extensions_of_fano {A k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing A] [IsNoetherianRing A] {b : Spec (.of A) ⟶ Spec (.of k)}
    (D : FanoFamily _ b) (φ : A →+* k) (hφ : Function.Surjective φ)
    (hy : Spec.map (CommRingCat.ofHom φ) ≫ b = 𝟙 _) :
    FinitePicardExtensionsAt D.f φ := by
  let _ : Smooth D.f := D.smooth
  let _ : IsProper D.f := D.proper
  let y := Spec.map (CommRingCat.ofHom φ)
  have hZ : FanoMember (fiberObject D.f y) := D.fano y hy
  have h₂ := fano_fibre_H2 (k := k) (Z := fiberObject D.f y) hZ
  intro S
  exact finite_picard_extension_of_fibre_H2 (X := D.total) (k := k) (A := A)
    D.f φ hφ h₂ S
end FanoThreefolds.PanelF.Claude20261208
