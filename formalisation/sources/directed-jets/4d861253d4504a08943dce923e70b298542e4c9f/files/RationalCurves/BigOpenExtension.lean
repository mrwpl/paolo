import RationalCurves.HeightOneGerms
import RationalCurves.TwistedQuotient

/-! Hartogs extension for the structure sheaf. A big open contains the
generic point and every point of codimension one. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Hartogs
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 3100

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  (fac : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
  {A B U : X.Opens}

def Big (U : X.Opens) : Prop :=
  genericPoint X ∈ U ∧ ∀ y : X, Order.coheight y = 1 → y ∈ U

include fac in
theorem affine (a : IsAffineOpen A) [Nonempty A] [Nonempty B] (b : B ≤ A)
    (h : ∀ y ∈ A, Order.coheight y = 1 → y ∈ B) :
    Function.Bijective (X.presheaf.map (homOfLE b).op) := by
  refine ⟨map_injective_of_isIntegral X _,?_⟩
  intro t
  let g := X.germToFunctionField B t
  have good : ∀ y ∈ A, Order.coheight y = 1 →
      ∃ u : X.presheaf.stalk y, algebraMap _ X.functionField u = g := by
    intro y hy hd
    exact ⟨X.presheaf.germ B y (h y hy hd) t,
      X.algebraMap_germ_eq_germToFunctionField (h y hy hd) t⟩
  obtain ⟨s,e⟩ := chart a fac g good
  refine ⟨s,(X.germToFunctionField_injective B) ?_⟩
  exact (X.presheaf.germ_res_apply (homOfLE b) _ _ s).trans e

include fac in
theorem functions (h : Big U) : IsIso (RelativeSerre.structureMap U.ι) := by
  apply BasisIso.local_iso _ (fun W => IsAffineOpen W ∧ Nonempty W)
  · intro W x hx
    obtain ⟨V,hV,hxV,hw⟩ := exists_isAffineOpen_mem_and_subset hx
    exact ⟨V,hxV,hw,hV,⟨x,hxV⟩⟩
  rintro W ⟨hw,hn⟩
  let B := U.ι ''ᵁ U.ι ⁻¹ᵁ W
  have hb : B = U ⊓ W := by
    unfold B
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf,Scheme.Opens.opensRange_ι]
  have mem : genericPoint X ∈ W := ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr
    (by simpa using hn)
  have : Nonempty B := ⟨⟨genericPoint X,hb.symm ▸ (show genericPoint X ∈ U ⊓ W from ⟨h.1,mem⟩)⟩⟩
  have c := affine (B := B) fac hw (U.ι.image_preimage_le W) (fun y hy hd =>
    hb.symm ▸ (show y ∈ U ⊓ W from ⟨h.2 y hd,hy⟩))
  let a := U.ι.appIso (U.ι ⁻¹ᵁ W)
  have hc : Function.Bijective (U.ι.app W ≫ a.inv) := by
    unfold a
    rw [Scheme.Hom.app_appIso_inv]
    exact c
  have ha := ConcreteCategory.bijective_of_isIso a.inv
  change Function.Bijective (U.ι.app W)
  refine ⟨fun x y e => hc.1 (congrArg a.inv e),fun y => ?_⟩
  obtain ⟨x,hx⟩ := hc.2 (a.inv y)
  exact ⟨x,ha.1 hx⟩

end
end RationalCurves.Hartogs
