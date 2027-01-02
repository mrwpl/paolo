import RationalCurves.ProjectionSections
import MiyaokaMori.AlgebraicGeometry.Modules.Pullback.SectionRestrictionSequenceUnitCompat
import MiyaokaMori.AlgebraicGeometry.Modules.Pullback.ClosedImmersionUnitEpi
import MiyaokaMori.AlgebraicGeometry.Modules.Coherent.Stacks01xz

/-! Identify the actual restriction to a closed subscheme with the
last arrow of the twisted ideal sequence, via the projection formula.
No regular immersion or Cartier hypothesis is used. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.RelativeSerre
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600

variable {X Y C : Scheme.{u}}


open CategoryTheory.Limits

variable (i : Y ⟶ X)

abbrev structureMap : 𝟙_ X.Modules ⟶ (pushforward i).obj (𝟙_ Y.Modules) :=
  SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom

abbrev ideal := kernel (structureMap i)
abbrev sequence := ShortComplex.kernelSequence (structureMap i)

theorem exactIdeal [IsClosedImmersion i] : (sequence i).ShortExact := by
  have : Epi (structureMap i) := epi_unitToPushforwardObjUnit_of_isClosedImmersion i
  exact ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact _) inferInstance
    (show Epi (structureMap i) from inferInstance)

theorem ideal_coherent [IsClosedImmersion i] [IsLocallyNoetherian X] :
    (ideal i).IsCoherent := by
  have : (𝟙_ X.Modules).IsLineBundle := inferInstanceAs (SheafOfModules.unit X.ringCatSheaf).IsLineBundle
  have : (𝟙_ Y.Modules).IsLineBundle := inferInstanceAs (SheafOfModules.unit Y.ringCatSheaf).IsLineBundle
  have : (𝟙_ X.Modules).IsCoherent := isCoherent_of_isLocallyFree _
  have : (𝟙_ X.Modules).IsQuasicoherent := isQuasicoherent_of_isLocallyFree _
  have : (𝟙_ Y.Modules).IsQuasicoherent := isQuasicoherent_of_isLocallyFree _
  have : ((pushforward i).obj (𝟙_ Y.Modules)).IsQuasicoherent :=
    isQuasicoherent_pushforward i _
  have : (ideal i).IsQuasicoherent := (isQuasicoherent_kernel (structureMap i)).1
  exact isCoherent_of_mono (kernel.ι (structureMap i))

variable (M : X.Modules) [M.IsLineBundle]

def right :
    ((pushforward i).obj (𝟙_ Y.Modules) ⊗ M) ≅
      (pushforward i).obj ((Scheme.Modules.pullback i).obj M) :=
  (β_ _ M) ≪≫ projectionFormulaIso i M _ ≪≫ (pushforward i).mapIso (ρ_ _)

def left : (𝟙_ X.Modules ⊗ M) ≅ M := (β_ _ M) ≪≫ (ρ_ M)

theorem square :
    (structureMap i ▷ M) ≫ (right i M).hom =
      (left M).hom ≫ (pullbackPushforwardAdjunction i).unit.app M := by
  have H := SectionRestrictionSequenceAux.whiskerLeft_unitToPushforwardObjUnit_comp_projectionFormulaHom i M
  change (M ◁ structureMap i) ≫ _ = _ at H
  unfold right left
  simp only [Iso.trans_hom,Functor.mapIso_hom]
  rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc, Category.assoc]
  exact congrArg ((β_ (𝟙_ X.Modules) M).hom ≫ ·) H

theorem onto [IsClosedImmersion i] (U : X.Opens)
    (h : Subsingleton (Sheaf.H ((Scheme.Modules.pullback U.ι).obj
      (ideal i ⊗ M)).toAddCommGrpSheaf 1)) :
    Function.Surjective (((pullbackPushforwardAdjunction i).unit.app M).app U) := by
  intro t
  obtain ⟨a,ha⟩ := (ProjectiveSections.app_bijective (right i M).hom U).2 t
  obtain ⟨b,hb⟩ := twisted_lift (sequence i) (exactIdeal i) M U h a
  refine ⟨(left M).hom.app U b,?_⟩
  refine (congrArg (fun q => Scheme.Modules.Hom.app q U b) (square i M).symm).trans ?_
  exact (congrArg ((right i M).hom.app U) hb).trans ha

end
end RationalCurves.RelativeSerre
