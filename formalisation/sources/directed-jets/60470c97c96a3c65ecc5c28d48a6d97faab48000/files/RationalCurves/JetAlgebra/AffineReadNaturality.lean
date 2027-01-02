import RationalCurves.JetAlgebra.RadialRestrictionGeometry

/-! Affine reader identities proved using actual morphisms and the affine
point/reader equivalence. No coordinate presentation is assumed. -/

open CategoryTheory AlgebraicGeometry RationalCurves.AffinePoint
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
variable {Y : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]

theorem affineRead_restrict (V W : Y.affineOpens) (h : W.1 ≤ V.1)
    (g : space R ⟶ Y) (hW : ⊤ ≤ g ⁻¹ᵁ W.1) (hV : ⊤ ≤ g ⁻¹ᵁ V.1) :
    read g hV = (read g hW).comp (Y.presheaf.map (homOfLE h).op).hom := by
  apply point_inj V.2
  rw [point_read, ← point_restrict V W h, point_read]

theorem affineRead_change_ring (V : Y.affineOpens) (g : space R ⟶ Y)
    (hV : ⊤ ≤ g ⁻¹ᵁ V.1) (φ : R →+* S)
    (hS : ⊤ ≤ (Spec.map (CommRingCat.ofHom φ) ≫ g) ⁻¹ᵁ V.1) :
    read (Spec.map (CommRingCat.ofHom φ) ≫ g) hS = φ.comp (read g hV) := by
  apply point_inj V.2
  rw [point_read, ← change_ring V.2 (read g hV) φ, point_read]

theorem affineRead_congr (V : Y.affineOpens) {g g' : space R ⟶ Y} (e : g = g')
    (hg : ⊤ ≤ g ⁻¹ᵁ V.1) (hg' : ⊤ ≤ g' ⁻¹ᵁ V.1) : read g hg = read g' hg' := by
  apply point_inj V.2
  rw [point_read,point_read]
  exact e

end
end RationalCurves.JetAlgebra
