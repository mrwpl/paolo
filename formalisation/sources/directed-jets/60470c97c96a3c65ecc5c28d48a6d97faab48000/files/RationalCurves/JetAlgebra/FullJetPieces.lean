import RationalCurves.DirectedGeometry
import RationalCurves.FullTangentFrame
import RationalCurves.SmoothDimension
import MiyaokaMori.AlgebraicGeometry.Modules.Differentials.TangentBundle
import MiyaokaMori.AlgebraicGeometry.Modules.Coherent.Stacks01xz

/-! The actual weight sheaves of full-tangent cone jets, on any base mapping
to X. The atlas and its nonlinear transitions are reused from the existing
directed-jet construction with the identity tangent inclusion. This file
uses no Serre-vanishing or bend-and-break endpoint.

The global algebra structure, its augmentation associated graded, and its
compatibility with the new high/radial ideals are separate obligations.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 3200

variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)

local instance : Smooth (Cone.overField K X.toScheme) := X.smooth

def fullJetDimension : ℕ :=
  rankAtStalk (Omega (Cone.overField K X.toScheme)) (genericPoint X.toScheme)

local instance : SmoothOfRelativeDimension (fullJetDimension X) (Cone.overField K X.toScheme) :=
  smooth_dimension _

theorem full_tangent_coherent : (Tangent.fields (Cone.overField K X.toScheme)).IsCoherent := by
  have := Tangent.fields_lf (Cone.overField K X.toScheme)
  have hft := tangentBundle_toModules_isFiniteType X
  have : (Tangent.fields (Cone.overField K X.toScheme)).IsFiniteType :=
    isFiniteType_of_iso (dualSheafIsoOld (Omega (Cone.overField K X.toScheme))).symm hft
  exact isCoherent_of_isLocallyFree _

local instance : (Tangent.fields (Cone.overField K X.toScheme)).IsCoherent := full_tangent_coherent X

/-- Projectivity supplies the embedding and its actual bounded equations. -/
def fullJetData : Cone.Data (𝟙 (Tangent.fields (Cone.overField K X.toScheme))) :=
  Classical.choice (Cone.data_exists X.projective _)

def fullConeBundle {Y : Scheme.{u}} (f : Y ⟶ X.toScheme) : Y.Modules :=
  (Scheme.Modules.pullback (f ≫ Cone.seed (fullJetData X).equations)).obj
    (Cone.upstairs (fullJetData X).equations (𝟙 (Tangent.fields (Cone.overField K X.toScheme))))

def fullJetPiece (k : ℕ) [NeZero k] {Y : Scheme.{u}} (f : Y ⟶ X.toScheme) (m : ℕ) :
    Y.Modules :=
  (fullJetData X).directed (fullJetDimension X) (Or.inr inferInstance)
    (fullJetDimension X) k f (fun y => full_split _ _ (f y)) m

theorem fullJetPiece_rank (k : ℕ) [NeZero k] {Y : Scheme.{u}} (f : Y ⟶ X.toScheme) (m : ℕ) :
    BundleRank (fullJetPiece X k f m) ((Weights.jet k).count (fullJetDimension X + 1) m) :=
  (fullJetData X).directed_rank _ _ _ _ _ _ _

theorem fullJetPiece_locallyFree (k : ℕ) [NeZero k] {Y : Scheme.{u}}
    (f : Y ⟶ X.toScheme) (m : ℕ) : (fullJetPiece X k f m).IsLocallyFree :=
  (fullJetPiece_rank X k f m).lf

theorem fullJetPiece_finiteType (k : ℕ) [NeZero k] {Y : Scheme.{u}}
    (f : Y ⟶ X.toScheme) (m : ℕ) : (fullJetPiece X k f m).IsFiniteType :=
  (fullJetPiece_rank X k f m).ft

theorem fullJetPiece_stalk_rank (k : ℕ) [NeZero k] {Y : Scheme.{u}}
    (f : Y ⟶ X.toScheme) (m : ℕ) (y : Y) :
    rankAtStalk (fullJetPiece X k f m) y = (Weights.jet k).count (fullJetDimension X + 1) m :=
  (fullJetPiece_rank X k f m).stalk y

/-- Exact determinant formula obtained by the ordinary-degree triangular
calculation for the actual nonlinear coordinate substitutions. -/
def fullJetPiece_determinant (k : ℕ) [NeZero k] {Y : Scheme.{u}}
    (f : Y ⟶ X.toScheme) (m : ℕ) :
    moduleExteriorPower Y (fullJetPiece X k f m) ((Weights.jet k).count (fullJetDimension X + 1) m) ≅
      moduleNegativePower (moduleExteriorPower Y (fullConeBundle X f) (fullJetDimension X + 1))
        ((Weights.jet k).exponent (fullJetDimension X + 1) m) :=
  (fullJetData X).directed_det _ _ _ _ _ _ _

end
end RationalCurves.JetAlgebra
