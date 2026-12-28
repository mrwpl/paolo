import RationalCurves.SaturatedRankOne
import RationalCurves.GenericInjective

/-! A generic line in a bundle on a locally factorial integral scheme
extends as an actual line bundle, by saturation. The stalk image test
adapts Modules/GenericSaturationQuotientTorsionFree.lean from MiyaokaMori
19bb10861c147ef393d002cdb03489130b653880 (Apache-2.0). -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Primitive
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 3200

variable {X : Scheme.{u}} [IsIntegral X] (E : X.Modules)
  (W : Submodule X.functionField (E.stalk (genericPoint X)))

theorem stalk (x : X) (m : E.presheaf.stalk x) :
    m ∈ LinearMap.range (moduleStalkMap X x (genericSaturation.ι E W)) ↔
      moduleStalkToGenericFiber X E x m ∈ W := by
  constructor
  · rintro ⟨n, rfl⟩
    obtain ⟨U, hx, s, rfl⟩ := (genericSaturation E W).presheaf.exists_germ_eq n
    rw [moduleStalkMap_germ,moduleStalkToGenericFiber_germ]
    exact s.property _
  · intro hm
    obtain ⟨U, hx, s, rfl⟩ := E.presheaf.exists_germ_eq m
    have hs : s ∈ genericSaturationSections E W U := by
      intro hη
      simpa only [moduleStalkToGenericFiber_germ] using hm
    refine ⟨(genericSaturation E W).presheaf.germ U x hx ⟨s, hs⟩, ?_⟩
    convert moduleStalkMap_germ X x (genericSaturation.ι E W) U hx ⟨s, hs⟩ using 1
    rfl

variable [IsLocallyNoetherian X] [E.IsLocallyFree] [E.IsFiniteType]
  (fac : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))

include fac in
theorem invertible (h : Module.finrank X.functionField W = 1) :
    (genericSaturation E W).IsLineBundle := by
  let L := genericSaturation E W
  have : E.IsCoherent := isCoherent_of_isLocallyFree E
  have : E.IsQuasicoherent := IsCoherent.quasicoherent
  have : L.IsQuasicoherent := genericSaturation_isQuasicoherent E W
  have : L.IsCoherent := isCoherent_of_mono (genericSaturation.ι E W)
  have : L.IsFiniteType := IsCoherent.finiteType
  have : L.IsLocallyFree := by
    apply isLocallyFree_of_free_stalk
    intro x
    have := fac x
    obtain ⟨U,I,hx,⟨e⟩⟩ := exists_pullback_iso_free_of_isLocallyFree E x
    have : Finite I := finite_index_of_restrict_iso_free E U I e x hx
    have := free_stalk_of_restrict_iso_free E U I e x hx
    have := finite_stalk_of_isFiniteType E x
    exact Primitive.free (moduleStalkToGenericFiber X E x) (detect E x) W h
      (moduleStalkMap X x (genericSaturation.ι E W))
      (genericSaturation_stalkMap_injective E W x) (stalk E W x)
  have hη : rankAtStalk L (genericPoint X) = 1 :=
    (rankAtStalk_genericSaturation_genericPoint E W).trans h
  exact line L (ofStalkRank fun x => (rankAtStalk_eq_of_connected L x (genericPoint X)).trans hη)

end
end RationalCurves.Primitive
