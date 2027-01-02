import RationalCurves.JetAlgebra.ConeScalingNaturality
import RationalCurves.JetAlgebra.GlobalConeCoefficients

/-! Actual scaled seed morphisms into the pulled-back chosen cone. The
construction uses its actual homogeneous closed equations via the pinned
cone scaling map, then the actual scheme pullback. Naturality and the
centre condition follow from the checked scaling identities. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)

def fullScaledSeed {W : Scheme.{u}} (t : W ⟶ C.toScheme) (v : Γ(W,⊤)ˣ) :
    W ⟶ (fullTwistedCone X C f).left :=
  pullback.lift
    (twistedAffineCone.scale (fullConeLine X) (fullJetData X).N
      (fullJetData X).equations.deg (fullJetData X).equations.F (fullJetData X).equations.homogeneous
      v (t ≫ f ≫ Cone.tuple (fullJetData X).equations)) t
    (by rw [twistedAffineCone.scale_comp_hom, Category.assoc, Category.assoc,
      fullCone_tuple_over, Category.comp_id])

@[reassoc (attr := simp)]
theorem fullScaledSeed_fst {W : Scheme.{u}} (t : W ⟶ C.toScheme) (v : Γ(W,⊤)ˣ) :
    fullScaledSeed X C f t v ≫ pullback.fst (Cone.Z (fullJetData X).equations).hom f =
      twistedAffineCone.scale (fullConeLine X) (fullJetData X).N
        (fullJetData X).equations.deg (fullJetData X).equations.F (fullJetData X).equations.homogeneous
        v (t ≫ f ≫ Cone.tuple (fullJetData X).equations) := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem fullScaledSeed_over {W : Scheme.{u}} (t : W ⟶ C.toScheme) (v : Γ(W,⊤)ˣ) :
    fullScaledSeed X C f t v ≫ (fullTwistedCone X C f).hom = t := pullback.lift_snd _ _ _

theorem fullScaledSeed_one {W : Scheme.{u}} (t : W ⟶ C.toScheme) :
    fullScaledSeed X C f t 1 = t ≫ fullConeSection X C f := by
  apply pullback.hom_ext
  · rw [fullScaledSeed_fst, twistedAffineCone.scale_one, Category.assoc]
    change _ = t ≫ fullConeSection X C f ≫ pullback.fst (Cone.Z (fullJetData X).equations).hom f
    rw [show fullConeSection X C f ≫ pullback.fst (Cone.Z (fullJetData X).equations).hom f =
      f ≫ Cone.tuple (fullJetData X).equations from pullback.lift_fst _ _ _]
  · change fullScaledSeed X C f t 1 ≫ (fullTwistedCone X C f).hom =
        (t ≫ fullConeSection X C f) ≫ (fullTwistedCone X C f).hom
    rw [fullScaledSeed_over, Category.assoc, fullConeSection_over, Category.comp_id]

theorem fullScaledSeed_precomp {W Y : Scheme.{u}} (j : Y ⟶ W)
    (t : W ⟶ C.toScheme) (v : Γ(W,⊤)ˣ) :
    j ≫ fullScaledSeed X C f t v =
      fullScaledSeed X C f (j ≫ t) (Units.map j.appTop.hom.toMonoidHom v) := by
  apply pullback.hom_ext
  · rw [Category.assoc, fullScaledSeed_fst, fullScaledSeed_fst, cone_scale_precomp]
    simp only [Category.assoc]
  · change (j ≫ fullScaledSeed X C f t v) ≫ (fullTwistedCone X C f).hom =
        fullScaledSeed X C f (j ≫ t) (Units.map j.appTop.hom.toMonoidHom v) ≫
          (fullTwistedCone X C f).hom
    rw [Category.assoc, fullScaledSeed_over, fullScaledSeed_over]

theorem fullScaledSeed_center {W Y : Scheme.{u}} (j : Y ⟶ W)
    (t : W ⟶ C.toScheme) (v : Γ(W,⊤)ˣ) (hv : Units.map j.appTop.hom.toMonoidHom v = 1) :
    j ≫ fullScaledSeed X C f t v = (j ≫ t) ≫ fullConeSection X C f := by
  rw [fullScaledSeed_precomp, hv, fullScaledSeed_one]

end
end RationalCurves.JetAlgebra
