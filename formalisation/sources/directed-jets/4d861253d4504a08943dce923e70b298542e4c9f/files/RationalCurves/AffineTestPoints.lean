import Mathlib.AlgebraicGeometry.AffineScheme

/-! Ring-valued points of an affine open, as morphisms to the original
scheme. Track the map on sections and its compatibility with composition. -/

open CategoryTheory AlgebraicGeometry
universe u
namespace RationalCurves.AffinePoint
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 540000

variable {R A : Type u} [CommRing R] [CommRing A] {X Y : Scheme.{u}}
  {U : X.Opens} {V : Y.Opens} (h : IsAffineOpen U)

abbrev space (R : Type u) [CommRing R] := Spec (CommRingCat.of R)

def point (f : Γ(X,U) →+* R) : space R ⟶ X :=
  Spec.map (CommRingCat.ofHom f) ≫ h.fromSpec

theorem lands (f : Γ(X,U) →+* R) : ⊤ ≤ point h f ⁻¹ᵁ U := by
  intro x _
  change point h f x ∈ (U : Set X)
  rw [← h.range_fromSpec]
  exact ⟨_,rfl⟩

def read (x : space R ⟶ X) (a : ⊤ ≤ x ⁻¹ᵁ U) : Γ(X,U) →+* R :=
  (x.appLE U ⊤ a ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom).hom

theorem point_read (x : space R ⟶ X) (a : ⊤ ≤ x ⁻¹ᵁ U) : point h (read x a) = x := by
  change Spec.map (x.appLE U ⊤ a ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom) ≫ h.fromSpec = _
  rw [Spec.map_comp,Category.assoc,IsAffineOpen.SpecMap_appLE_fromSpec x h
    (isAffineOpen_top _) a,IsAffineOpen.fromSpec_top,SpecMap_ΓSpecIso_hom]
  exact (space R).isoSpec.hom_inv_id_assoc x

theorem point_inj : Function.Injective (point (R := R) h) := by
  intro f g e
  unfold point at e
  rw [cancel_mono] at e
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)

theorem read_point (f : Γ(X,U) →+* R) : read (point h f) (lands h f) = f :=
  point_inj h (point_read h _ _)

theorem change_ring (f : Γ(X,U) →+* R) (α : R →+* A) :
    Spec.map (CommRingCat.ofHom α) ≫ point h f = point h (α.comp f) := by
  rw [point,← Category.assoc,← Spec.map_comp]
  rfl

theorem along (g : X ⟶ Y) (hv : IsAffineOpen V) (a : U ≤ g ⁻¹ᵁ V)
    (f : Γ(X,U) →+* R) :
    point h f ≫ g = point hv (f.comp (g.appLE V U a).hom) := by
  rw [point,Category.assoc,← IsAffineOpen.SpecMap_appLE_fromSpec g hv h a,
    ← Category.assoc,← Spec.map_comp]
  rfl

end
end RationalCurves.AffinePoint
