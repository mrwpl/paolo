import RationalCurves.JetAlgebra.FullJetPieces
import RationalCurves.RadialRanks

/-! The genuine radial exact sequence after pullback by an arbitrary
map to X. This is the tangent extension used over C in the manuscript.
The proof adapts `Cone.RadialExtension` from this project's earlier proof;
the locally free quotient justifies pullback exactness without flatness
of the curve map. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 3200

variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)

local instance : Smooth (Cone.overField K X.toScheme) := X.smooth
local instance : SmoothOfRelativeDimension (fullJetDimension X) (Cone.overField K X.toScheme) :=
  smooth_dimension _
local instance : (Tangent.fields (Cone.overField K X.toScheme)).IsCoherent := full_tangent_coherent X

theorem full_tangent_rank : BundleRank (Tangent.fields (Cone.overField K X.toScheme))
    (fullJetDimension X) := by
  have := Tangent.fields_lf (Cone.overField K X.toScheme)
  have : (Tangent.fields (Cone.overField K X.toScheme)).IsFiniteType := IsCoherent.finiteType
  exact ofStalkRank (fun x => Pfaffian.stalk_on_split (full_split _ _ x))

variable {Y : Scheme.{u}} (f : Y ⟶ X.toScheme)

def fullConeComplex : ShortComplex Y.Modules :=
  (ShortComplex.kernelSequence (Cone.projection (fullJetData X).equations
    (𝟙 (Tangent.fields (Cone.overField K X.toScheme))))).map
      (Scheme.Modules.pullback (f ≫ Cone.seed (fullJetData X).equations))

def fullConeLeft : (fullConeComplex X f).X₁ ≅ SheafOfModules.unit Y.ringCatSheaf :=
  (Scheme.Modules.pullback (f ≫ Cone.seed (fullJetData X).equations)).mapIso
    (Cone.radialLine (fullJetData X).equations (𝟙 (Tangent.fields (Cone.overField K X.toScheme)))) ≪≫
      pullbackUnitIso _

def fullConeRight : (fullConeComplex X f).X₃ ≅
    (Scheme.Modules.pullback f).obj (Tangent.fields (Cone.overField K X.toScheme)) :=
  (pullbackComp (f ≫ Cone.seed (fullJetData X).equations) (Cone.π₂ (fullJetData X).equations) ≪≫
    pullbackCongr (show (f ≫ Cone.seed (fullJetData X).equations) ≫
      Cone.π₂ (fullJetData X).equations = f by
        rw [Category.assoc,Cone.seed_right,Category.comp_id])).app _

theorem fullConeComplex_shortExact : (fullConeComplex X f).ShortExact := by
  have hl := (full_tangent_rank X).pull (Cone.π₂ (fullJetData X).equations)
  let S := ShortComplex.kernelSequence (Cone.projection (fullJetData X).equations
    (𝟙 (Tangent.fields (Cone.overField K X.toScheme))))
  have : S.X₃.IsLocallyFree := by exact hl.lf
  have : S.X₃.IsFiniteType := by exact hl.ft
  exact pullback_shortExact_of_locallyFree _
    (Cone.radial_sequence (fullJetData X).equations (𝟙 (Tangent.fields (Cone.overField K X.toScheme))))

def fullConeInclusion : SheafOfModules.unit Y.ringCatSheaf ⟶ fullConeBundle X f :=
  (fullConeLeft X f).inv ≫ (fullConeComplex X f).f

def fullConeProjection : fullConeBundle X f ⟶
    (Scheme.Modules.pullback f).obj (Tangent.fields (Cone.overField K X.toScheme)) :=
  (fullConeComplex X f).g ≫ (fullConeRight X f).hom

theorem fullCone_zero : fullConeInclusion X f ≫ fullConeProjection X f = 0 := by
  rw [fullConeInclusion,fullConeProjection,Category.assoc,ShortComplex.zero_assoc,
    zero_comp,comp_zero]

/-- The exact sequence 0 → O → E → f*TX → 0 with its specified maps. -/
def fullConeSequence : Radial.Sequence (fullConeBundle X f)
    ((Scheme.Modules.pullback f).obj (Tangent.fields (Cone.overField K X.toScheme))) where
  i := fullConeInclusion X f
  p := fullConeProjection X f
  zero := fullCone_zero X f
  exact := by
    let S := ShortComplex.mk _ _ (fullCone_zero X f)
    let e : fullConeComplex X f ≅ S :=
      ShortComplex.isoMk (fullConeLeft X f) (Iso.refl _) (fullConeRight X f)
        (by
          change (fullConeLeft X f).hom ≫ (fullConeLeft X f).inv ≫
            (fullConeComplex X f).f = (fullConeComplex X f).f ≫ 𝟙 _
          rw [Iso.hom_inv_id_assoc,Category.comp_id])
        (by
          change 𝟙 _ ≫ fullConeProjection X f = _
          rw [Category.id_comp]
          rfl)
    exact ShortComplex.shortExact_of_iso e (fullConeComplex_shortExact X f)

theorem fullConeBundle_rank : BundleRank (fullConeBundle X f) (fullJetDimension X + 1) :=
  (fullConeSequence X f).rank ((full_tangent_rank X).pull f)

def fullConeBundle_determinant :
    moduleExteriorPower Y (fullConeBundle X f) (fullJetDimension X + 1) ≅
      moduleExteriorPower Y ((Scheme.Modules.pullback f).obj
        (Tangent.fields (Cone.overField K X.toScheme))) (fullJetDimension X) :=
  (fullConeSequence X f).det ((full_tangent_rank X).pull f)

end
end RationalCurves.JetAlgebra
