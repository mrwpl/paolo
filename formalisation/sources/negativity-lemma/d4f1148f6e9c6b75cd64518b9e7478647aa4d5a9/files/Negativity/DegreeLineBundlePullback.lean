import Negativity.PullbackUnit
import Mathlib.AlgebraicGeometry.Restrict

/-! Pullback preserves the genuine local rank-one condition for module sheaves. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- A line bundle stays locally free of rank one under any scheme morphism. -/
theorem LineBundle.isLineBundle_pullback
    {X Y : Scheme.{u}} (f : X ⟶ Y) (L : LineBundle Y) :
    IsLineBundle (L.pullbackCarrier f) := by
  intro x
  obtain ⟨U, hy, ⟨e⟩⟩ := L.isLineBundle (f.base x)
  let W : X.Opens := f ⁻¹ᵁ U
  let fU : W.toScheme ⟶ U.toScheme := f ∣_ U
  refine ⟨W, hy, ⟨?_⟩⟩
  let p₁ := (Scheme.Modules.restrictFunctorIsoPullback W.ι).app
      ((Scheme.Modules.pullback f).obj L.carrier)
  let p₂ := (Scheme.Modules.pullbackComp W.ι f).app L.carrier
  let p₃ := (Scheme.Modules.pullbackCongr (morphismRestrict_ι f U).symm).app L.carrier
  let p₄ := (Scheme.Modules.pullbackComp fU U.ι).app L.carrier
  let p₅ := (Scheme.Modules.pullback fU).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app L.carrier).symm
  let p₆ := (Scheme.Modules.pullback fU).mapIso e
  exact p₁ ≪≫ p₂ ≪≫ p₃ ≪≫ p₄.symm ≪≫ p₅ ≪≫ p₆ ≪≫ pullbackUnitIso fU

/-- The categorical inverse-image sheaf, packaged as a line bundle. -/
def LineBundle.pullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    (L : LineBundle Y) : LineBundle X where
  carrier := L.pullbackCarrier f
  isLineBundle := L.isLineBundle_pullback f

end Negativity
