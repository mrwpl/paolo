import RationalCurves.SaturatedDeterminant
import RationalCurves.DualExtension

/-! The actual reflexive determinant and its ordinary exterior-power
description over the regular locus of a saturated distribution. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules RationalCurves.Pfaffian
universe u
namespace RationalCurves.Reflexive
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 3300

variable {X : Scheme.{u}}

def det (V : X.Modules) (r : ℕ) : X.Modules :=
  moduleSheafDual (moduleSheafDual (moduleExteriorPower X V r))

theorem factorial (Y : Scheme.{u}) [IsIntegral Y] [IsLocallyNoetherian Y] [Y.IsRegular]
    (y : Y) : UniqueFactorizationMonoid (Y.presheaf.stalk y) := by
  have := Scheme.IsRegular.isRegularLocalRing_stalk (X := Y) y
  exact IsRegularLocalRing.uniqueFactorizationMonoid _

variable [IsIntegral X] [IsLocallyNoetherian X] [X.IsRegular]
  {T V : X.Modules} [V.IsCoherent] [T.IsLocallyFree] [T.IsFiniteType]
  (i : V ⟶ dualSheaf T) [Mono i] (sat : (cokernel i).IsTorsionFree)
  {x : X} (hx : x ∈ regular i)

def toSaturated :
    det V (rankAtStalk V x) ≅ determinant i (rankAtStalk V x) :=
  have := determinant_line i hx (factorial X)
  bidual (factorial X) (big i sat hx) (canonical i (rankAtStalk V x)) (canonical_regular i hx)

include i sat hx in
theorem isLine : (det V (rankAtStalk V x)).IsLineBundle := by
  have := determinant_line i hx (factorial X)
  exact IsLineBundle.of_iso (toSaturated i sat hx).symm

def onRegular :
    (Scheme.Modules.pullback (regular i).ι).obj (det V (rankAtStalk V x)) ≅
      moduleExteriorPower (regular i).toScheme
        ((Scheme.Modules.pullback (regular i).ι).obj V) (rankAtStalk V x) :=
  have := determinant_line i hx (factorial X)
  have := canonical_regular i hx
  (Scheme.Modules.pullback (regular i).ι).mapIso (toSaturated i sat hx) ≪≫
    (asIso ((Scheme.Modules.pullback (regular i).ι).map
      (canonical i (rankAtStalk V x)))).symm ≪≫
    moduleExteriorPullbackIso (regular i).ι V (rankAtStalk V x)

end
end RationalCurves.Reflexive
