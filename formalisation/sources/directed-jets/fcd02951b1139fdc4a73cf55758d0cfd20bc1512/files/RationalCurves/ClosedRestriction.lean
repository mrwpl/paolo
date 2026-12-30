import RationalCurves.TwistedQuotient

/-! One bound on each affine open on the base. This is a statement
of actual section lifting for restriction to the fixed closed subscheme. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.RelativeSerre
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600

variable {X Y C : Scheme.{u}}

variable (p : X ⟶ C) [IsProper p] [IsLocallyNoetherian C]
  (i : Y ⟶ X) [IsClosedImmersion i] (L : X.Modules) [L.IsLineBundle]

theorem lift (V : C.affineOpens)
    (amp : IsAmple ((Scheme.Modules.pullback (p ⁻¹ᵁ V.1).ι).obj L)) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ M : X.Modules, M.IsLineBundle → (M ≅ tensorPow L m) →
      Function.Surjective (((pullbackPushforwardAdjunction i).unit.app M).app (p ⁻¹ᵁ V.1)) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have := ideal_coherent i
  obtain ⟨N,hN⟩ := affine_vanishing (ideal i) L p V amp
  exact ⟨N,fun m hm M hM e => onto i M _ (hN m hm M e)⟩

end
end RationalCurves.RelativeSerre
