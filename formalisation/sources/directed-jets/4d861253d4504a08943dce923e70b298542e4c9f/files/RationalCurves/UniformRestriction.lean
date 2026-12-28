import RationalCurves.RelativeSections
import RationalCurves.ClosedRestriction

/-! A single exponent works over the whole base. This compares
the actual pushforwards by the map induced by the adjunction unit. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.RelativeSerre
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600

variable {X Y C : Scheme.{u}}

variable (p : X ⟶ C) [IsProper p] [IsLocallyNoetherian C] [CompactSpace C]
  (i : Y ⟶ X) [IsClosedImmersion i] (L : X.Modules) [L.IsLineBundle]

theorem uniform
    (amp : ∀ V : C.affineOpens, IsAmple ((Scheme.Modules.pullback (p ⁻¹ᵁ V.1).ι).obj L)) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ M : X.Modules, M.IsLineBundle → (M ≅ tensorPow L m) →
      Epi ((pushforward p).map ((pullbackPushforwardAdjunction i).unit.app M)) := by
  obtain ⟨N,hN⟩ := finite_cover (C := C)
    (fun V m => ∀ M : X.Modules, M.IsLineBundle → (M ≅ tensorPow L m) →
      Function.Surjective (((pullbackPushforwardAdjunction i).unit.app M).app (p ⁻¹ᵁ V.1)))
    (fun V => lift p i L V (amp V))
  refine ⟨N,?_⟩
  intro m hm M hM e
  let R := (Scheme.Modules.pullback i).obj M
  have : R.IsLineBundle := inferInstance
  have : R.IsQuasicoherent := isQuasicoherent_of_isLocallyFree R
  have : ((pushforward i).obj R).IsQuasicoherent := isQuasicoherent_pushforward i R
  have : ((pushforward p).obj ((pushforward i).obj R)).IsQuasicoherent :=
    isQuasicoherent_pushforward p _
  apply covered (B := (pushforward p).obj ((pushforward i).obj R))
  intro x
  obtain ⟨V,hx,h⟩ := hN m hm x
  exact ⟨V,hx,fun t => h M hM e t⟩

end
end RationalCurves.RelativeSerre
