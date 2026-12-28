import RationalCurves.BigOpenExtension

/-! A map into a line bundle extends uniquely across the omitted
locus, by the projection formula and the unit of pullback. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.Hartogs
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 3100

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  (fac : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
  {U : X.Opens} (h : Big U)
  (L : X.Modules) [L.IsLineBundle]

include fac h in
theorem line : IsIso ((pullbackPushforwardAdjunction U.ι).unit.app L) := by
  have := functions fac h
  have e : (pullbackPushforwardAdjunction U.ι).unit.app L =
      (RelativeSerre.left L).inv ≫ (RelativeSerre.structureMap U.ι ▷ L) ≫
      (RelativeSerre.right U.ι L).hom := by
    rw [RelativeSerre.square,← Category.assoc,Iso.inv_hom_id,Category.id_comp]
  rw [e]
  infer_instance

include fac h in
theorem extend {E : X.Modules}
    (φ : (Scheme.Modules.pullback U.ι).obj E ⟶ (Scheme.Modules.pullback U.ι).obj L) :
    ∃! ψ : E ⟶ L, (Scheme.Modules.pullback U.ι).map ψ = φ := by
  let A := pullbackPushforwardAdjunction U.ι
  let t := A.homEquiv E ((Scheme.Modules.pullback U.ι).obj L)
  have := line fac h L
  let z := asIso ((pullbackPushforwardAdjunction U.ι).unit.app L)
  have comm (g : E ⟶ L) : t ((Scheme.Modules.pullback U.ι).map g) = g ≫ z.hom := by
    exact (A.unit.naturality g).symm
  refine ⟨t φ ≫ z.inv,t.injective ?_,?_⟩
  · rw [comm,Category.assoc,z.inv_hom_id]
    exact Category.comp_id (t φ)
  · intro g hg
    rw [← hg,comm,Category.assoc,z.hom_inv_id]
    exact (Category.comp_id g).symm

end
end RationalCurves.Hartogs
