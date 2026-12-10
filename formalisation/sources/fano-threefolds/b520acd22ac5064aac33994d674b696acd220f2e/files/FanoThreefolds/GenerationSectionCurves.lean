import FanoThreefolds.RecognitionGeneration
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.SubcurveFieldExtension
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingDimensionDuality
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Positivity
import StacksFrontier.AlgebraicGeometry.Curves.InseparableGenusChangeCurveDimension
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.SerreCondition
import StacksFrontier.AlgebraicGeometry.Properties.CohenMacaulayCharacterization
import StacksFrontier.AlgebraicGeometry.Properties.Dimension
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular
import StacksFrontier.AlgebraicGeometry.Blowup.TwistFlatness
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingComplexClosedSubscheme
import StacksFrontier.AlgebraicGeometry.Duality.EffectiveCartierAdjunctionModule
import StacksFrontier.AlgebraicGeometry.Duality.ExceptionalDualizingSheafIdentification
import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.SmoothDualizingModule
import StacksFrontier.CategoryTheory.Sites.Cohomology.KFlat.ResolutionsOnARingedSite
import FanoThreefolds.RecognitionSections
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.PicardForm

/-! ## First cohomology of subcurves -/

section


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
universe u

namespace FanoThreefolds

private theorem ideal_eq_bot_of_ambientQuotient_iso {C : Scheme.{u}} (I : C.IdealSheafData)
    [IsIso (ambientToClosedSubscheme I)] : I = ⊥ := by
  apply le_antisymm _ bot_le
  intro U x hx
  change x = 0
  have zero := (ambientToClosedSubscheme_app_eq_zero_iff_mem_ideal I U x).2 hx
  exact (ConcreteCategory.bijective_of_isIso ((ambientToClosedSubscheme I).app U.1)).1
    (zero.trans (map_zero _).symm)

/-- On a proper curve with scalar constants and trivial normalized dualizing sheaf,
every proper closed subscheme has vanishing first structure-sheaf cohomology. -/
theorem subcurveH1_eq_zero_of_trivialDualizing {k : Type u} [Field k] {C : Scheme.{u}}
    (f : C ⟶ Spec (.of k)) [IsProper f] (hd : topologicalKrullDim C ≤ 1)
    (constants : Module.finrank k (cohomologyOverField k f (SheafOfModules.unit C.ringCatSheaf) 0) = 1)
    (duality : Nonempty (Stacks.Duality.dualizingSheafOverField f ≅ SheafOfModules.unit C.ringCatSheaf))
    (I : C.IdealSheafData) (proper : I ≠ ⊥) :
    Module.finrank k (cohomologyOverField k (I.subschemeι ≫ f)
      (SheafOfModules.unit I.subscheme.ringCatSheaf) 1) = 0 := by
  letI := Scheme.Modules.linearOverBase f
  letI : Functor.Linear k (globalSectionsOver f) := globalSectionsOver_linear_linearOverBase f
  letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian f
  let O := ambientStructureSheaf C
  let F := closedSubschemeStructureSheaf I
  let π : O ⟶ F := ambientToClosedSubscheme I
  letI : Epi π := ambientToClosedSubscheme_epi I
  letI : F.IsCoherent := isCoherent_closedSubschemeStructureSheaf I
  have rank : Module.finrank k (O ⟶ O) = 1 :=
    (finrank_cohomologyOverField_zero_eq_finrank_hom_unit f O).symm.trans constants
  have hid : 𝟙 O ≠ 0 := by
    intro heq
    have hzero := (IsZero.iff_id_eq_zero O).mpr heq
    letI : Subsingleton (O ⟶ O) := ⟨hzero.eq_of_src⟩
    have h : Module.finrank k (O ⟶ O) = 0 := Module.finrank_zero_of_subsingleton
    omega
  have noMap (g : F ⟶ O) : g = 0 := by
    obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one rank hid (π ≫ g)
    by_cases h : a = 0
    · apply (cancel_epi π).mp
      simpa [h] using ha.symm
    · have hu : IsIso (a • 𝟙 O) :=
        ⟨⟨a⁻¹ • 𝟙 O, by simp [Linear.smul_comp, Linear.comp_smul, smul_smul, h],
            by simp [Linear.smul_comp, Linear.comp_smul, smul_smul, h]⟩⟩
      letI : IsIso (π ≫ g) := ha ▸ hu
      letI : Mono π := mono_of_mono π g
      letI : IsIso π := isIso_of_mono_of_epi π
      exact (proper (ideal_eq_bot_of_ambientQuotient_iso I)).elim
  obtain ⟨e⟩ := duality
  haveI : Subsingleton (F ⟶ Stacks.Duality.dualizingSheafOverField f) :=
    ((Iso.refl F).homCongr e).subsingleton_congr.mpr
      (show Subsingleton (F ⟶ O) from ⟨fun a b => (noMap a).trans (noMap b).symm⟩)
  exact (finrank_cohomologyOverField_pushforward_of_isClosedImmersion k I.subschemeι f _ 1).trans
    ((finrank_hom_dualizingSheafOverField_eq_finrank_cohomologyOverField_one f hd F
      (isQuasicoherent_of_isCoherent F)).symm.trans Module.finrank_zero_of_subsingleton)

/-- An ample line bundle of degree at least two on a reduced proper curve with
scalar constants, genus one and trivial normalized dualizing sheaf is globally generated. -/
theorem curveGenerates_of_trivialDualizing {k : Type u} [Field k] {C : Scheme.{u}}
    (f : C ⟶ Spec (.of k)) [IsProper f] [IsReduced C] (hd : topologicalKrullDim C = 1)
    (constants : Module.finrank k (cohomologyOverField k f (SheafOfModules.unit C.ringCatSheaf) 0) = 1)
    (h1 : Module.finrank k (cohomologyOverField k f (SheafOfModules.unit C.ringCatSheaf) 1) = 1)
    (duality : Nonempty (Stacks.Duality.dualizingSheafOverField f ≅ SheafOfModules.unit C.ringCatSheaf))
    (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L] (ample : Scheme.Modules.IsAmple C L)
    (degree : 2 ≤ invertibleCurveDegree k f hd.le L) :
    Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(L, ⊤) → Γ(L, ⊤)) := by
  apply generatesStalks_id_of_isGeneratedByGlobalSections
  apply isGeneratedByGlobalSections_of_subcurve_bounds f hd.le L
  · intro I _ _ hI hproper
    have hz := subcurveH1_eq_zero_of_trivialDualizing f hd.le constants duality I hproper
    rw [hz, ← intersectionNumber_one_eq_invertibleCurveDegree k f I.subschemeι hI.le L]
    simp only [Nat.cast_zero, mul_zero]
    exact (intersectionNumber_pos k f I.subschemeι 1 hI (fun _ => L) (fun _ => ample)).le
  · rw [h1, constants]
    omega
  · rw [h1, constants]
    omega

end FanoThreefolds

end

/-! ## Generic lengths of a Cartier intersection -/

section


open AlgebraicGeometry CategoryTheory
universe u
namespace FanoThreefolds

/-- A Cartier divisor in a locally Noetherian Cohen–Macaulay scheme is Cohen–Macaulay. -/
theorem cartierCutCohenMacaulay {X : Scheme.{u}} [IsLocallyNoetherian X]
    (D : X.IdealSheafData) (cartier : Stacks.Divisors.IsEffectiveCartierDivisor D)
    (cm : IsCohenMacaulay X) : IsCohenMacaulay D.subscheme := by
  letI : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian D.subschemeι
  apply (isCohenMacaulay_iff_forall_hasPropertySk D.subscheme).2
  intro n
  exact isEffectiveCartierDivisor_hasPropertySk D cartier (n + 1) (by omega)
    ((isCohenMacaulay_iff_forall_hasPropertySk X).1 cm (n + 1))

/-- On an S₁ scheme reducedness can be tested by checking the length of the
local ring itself at each generic point of an irreducible component. -/
theorem reduced_iff_genericPointLength_one {C : Scheme.{u}} [IsLocallyNoetherian C]
    (serre : HasPropertySk C 1) :
    IsReduced C ↔ ∀ η : genericPoints C,
      Module.length (C.presheaf.stalk η.1) (C.presheaf.stalk η.1) = 1 := by
  constructor
  · intro h η
    letI : IsReduced C := h
    letI := (isField_stalk_of_closure_mem_irreducibleComponents C η.1 η.2).toField
    exact Module.length_eq_one _ _
  · intro h
    refine (isReduced_iff_hasPropertyS1_and_isRegularInCodimension_zero C).2 ⟨serre, ?_⟩
    intro x hx
    let A := C.presheaf.stalk x
    have dim : ringKrullDim A = 0 := le_antisymm hx ringKrullDim_nonneg_of_nontrivial
    have gen := (ringKrullDim_stalk_eq_zero_iff_mem_genericPoints C x).mp dim
    haveI : IsSimpleModule A A := Module.length_eq_one_iff.mp (h ⟨x, gen⟩)
    letI := (Ring.isField_iff_isSimpleOrder_ideal.mpr (inferInstance : IsSimpleOrder (Ideal A))).toField
    change IsRegularLocalRing A
    simp [isRegularLocalRing_iff, IsLocalRing.maximalIdeal_eq_bot, dim]

/-- Two successive Cartier cuts of a smooth scheme have no embedded contribution
to reducedness. Precisely the local lengths at their component generic points
must be one. No smoothness or irreducibility of either member is required. -/
theorem smoothCartierPair_reduced_iff_genericPointLength_one {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [Smooth s] (D : X.IdealSheafData)
    (hd : Stacks.Divisors.IsEffectiveCartierDivisor D) (C : D.subscheme.IdealSheafData)
    (hc : Stacks.Divisors.IsEffectiveCartierDivisor C) :
    IsReduced C.subscheme ↔ ∀ η : genericPoints C.subscheme,
      Module.length (C.subscheme.presheaf.stalk η.1) (C.subscheme.presheaf.stalk η.1) = 1 := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian D.subschemeι
  letI : IsLocallyNoetherian C.subscheme := LocallyOfFiniteType.isLocallyNoetherian C.subschemeι
  have cmD := cartierCutCohenMacaulay D hd (isCohenMacaulay_of_isRegular (isRegular_of_smooth_over_field s))
  have cmC := cartierCutCohenMacaulay C hc cmD
  exact reduced_iff_genericPointLength_one ((isCohenMacaulay_iff_forall_hasPropertySk C.subscheme).1 cmC 1)

end FanoThreefolds

end

/-! ## The dualizing sheaf of a regular intersection -/

section


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits RingedSpaceModuleAdjunction
open MonoidalCategory Opposite Stacks.Duality
open Stacks.Ample (tensorPowModule tensorPowModuleAddIso tensorPowModuleOneIso tensorPowModuleZeroIso)

universe u
namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance generationCutMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

private noncomputable abbrev cutNormalTensor {W : Scheme.{u}} (D : W.IdealSheafData)
    (G : W.Modules) : D.subscheme.Modules :=
  ((Scheme.Modules.pullback D.subschemeι).obj (Stacks.Divisors.divisorSheaf D)) ⊗
    ((Scheme.Modules.pullback D.subschemeι).obj G)

section StandardModel

attribute [local instance 10000] HasDerivedCategory.standard

/-- Resolve the Cartier quotient, tensor by the flat bundle, and descend the
resulting single-degree complex along the fully faithful direct image. -/
private noncomputable def cartierSingleStandard {W : Scheme.{u}} (D : W.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor D] (G : W.Modules)
    [Stacks.Ample.IsInvertibleModule W G] :
    (Stacks.Divisors.closedQuotient D).derivedSheafHomExactSupport.obj
      ((DerivedCategory.singleFunctor W.Modules 0).obj G) ≅
        (DerivedCategory.singleFunctor D.subscheme.Modules 1).obj (cutNormalTensor D G) := by
  let Q := Stacks.Divisors.closedQuotient D
  let T := Stacks.SheafOfModules.canonicalDerivedTensorProduct
    (Stacks.SheafOfModules.ringedSite W.sheaf)
  let N := (Stacks.Divisors.normalShortComplex D).X₃
  have hG := Stacks.SheafOfModules.KFlatResolution.kFlat_single_of_isFlat
    (Stacks.SheafOfModules.ringedSite W.sheaf).O G
    (Stacks.SheafOfModules.isFlat_of_isInvertible (X := W.toRingedSpace) G
      ‹Stacks.Ample.IsInvertibleModule W G›) 0
  letI := T.commShift_right ((DerivedCategory.singleFunctor _ 0).obj G)
  let unshift := ((DerivedCategory.singleFunctors W.Modules).shiftIso (-1) 1 0 (by decide)).app N
  refine (modulePushforward Q.i).isoSingleOfFullyFaithful _ _ 1
    (Stacks.Divisors.pushforwardDerivedSheafHomExactSupportTensorIso D _ ≪≫
      (T.tensor.obj ((DerivedCategory.singleFunctor _ 0).obj G)).mapIso unshift.symm ≪≫
      ((T.tensor.obj ((DerivedCategory.singleFunctor _ 0).obj G)).commShiftIso (-1 : ℤ)).app _ ≪≫
      (shiftFunctor _ (-1 : ℤ)).mapIso (T.tensorSingleIso G N hG) ≪≫
      ((DerivedCategory.singleFunctors W.Modules).shiftIso (-1) 1 0 (by decide)).app _ ≪≫
      (DerivedCategory.singleFunctor W.Modules 1).mapIso (Stacks.Divisors.nonempty_tensor_pushforward_iso D G).some)

end StandardModel

attribute [local instance] ModuleCat.hasDerivedCategory _root_.SheafOfModules.hasDerivedCategory
  AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

private local instance generationCutQuasiSeparated {W V : Scheme.{u}} (s : W ⟶ V)
    [IsProper s] (D : W.IdealSheafData) : QuasiSeparated (D.subschemeι ≫ s) := by
  have mono {A B : Scheme.{u}} (i : A ⟶ B) [IsClosedImmersion i] : Mono i := inferInstance
  letI := mono D.subschemeι
  letI sep : IsSeparated s := ‹IsProper s›.toIsSeparated
  exact @quasiSeparated_comp _ _ _ D.subschemeι s
    (AlgebraicGeometry.instQuasiSeparatedOfMonoScheme D.subschemeι)
    (AlgebraicGeometry.IsSeparated.instQuasiSeparated s)

set_option maxHeartbeats 900000

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

/-- Cartier adjunction for the normalized complex over a field, when its ambient
value is an invertible module in a single degree. -/
private noncomputable def normalizedCartierCut {k : Type u} [Field k] {W : Scheme.{u}}
    (s : W ⟶ Spec (.of k)) [IsProper s] (D : W.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor D] (G : W.Modules)
    [Stacks.Ample.IsInvertibleModule W G] (d : ℤ)
    (e : (dualizingComplexOverField s).obj ≅ (DerivedCategory.singleFunctor W.Modules (-d)).obj G) :
    (dualizingComplexOverField (D.subschemeι ≫ s)).obj ≅
      (DerivedCategory.singleFunctor D.subscheme.Modules (1 - d)).obj (cutNormalTensor D G) := by
  let Q := Stacks.Duality.closedQuotient D.subschemeι
  letI stdW := HasDerivedCategory.standard (SheafOfModules.{u} (structureSheafRing Q.X))
  letI stdD := HasDerivedCategory.standard (SheafOfModules.{u} (structureSheafRing Q.Z))
  letI locW : HasDerivedCategory.{u} (SheafOfModules.{u} (structureSheafRing Q.X)) :=
    AlgebraicGeometry.Scheme.Modules.hasDerivedCategory W
  letI locD : HasDerivedCategory.{u} (SheafOfModules.{u} (structureSheafRing Q.Z)) :=
    AlgebraicGeometry.Scheme.Modules.hasDerivedCategory D.subscheme
  let R := LocallySmall.derivedSheafHomExactSupport D.subschemeι
  let elem : R.obj ((DerivedCategory.singleFunctor W.Modules 0).obj G) ≅
      (DerivedCategory.singleFunctor D.subscheme.Modules 1).obj (cutNormalTensor D G) :=
    R.mapIso ((StacksDraft.DerivedModel.modelSingleFunctorIso stdW locW 0).app G).symm ≪≫
      ((Stacks.Duality.AnyModel.derivedSheafHomExactSupportModelIso Q stdW stdD locW locD).app _).symm ≪≫
      (StacksDraft.DerivedModel.modelEquiv stdD locD).functor.mapIso (cartierSingleStandard D G) ≪≫
      (StacksDraft.DerivedModel.modelSingleFunctorIso stdD locD 1).app _
  letI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace D.subscheme := QuasiCompact.compactSpace_of_compactSpace (D.subschemeι ≫ s)
  letI : QuasiSeparatedSpace D.subscheme := quasiSeparatedSpace_of_quasiSeparated (D.subschemeι ≫ s)
  letI := (LocallySmall.derivedModulePushforwardSheafHomExactSupportAdjunction D.subschemeι).rightAdjointCommShift ℤ
  have bounded : DerivedCategoryB.IsBoundedBelow (dualizingComplexOverField s).obj :=
    ⟨-d, fun n hn => (DerivedCategory.isZero_of_isGE _ (-d) n hn).of_iso
      ((DerivedCategory.homologyFunctor _ n).mapIso e)⟩
  exact relativeDualizingComplexClosedImmersionIso D.subschemeι s _ _
      ((pseudoCoherent_iff_locallyOfFiniteType _).2 inferInstance) _ bounded ≪≫
    R.mapIso (e ≪≫ (((DerivedCategory.singleFunctors W.Modules).shiftIso d (-d) 0 (by omega)).app G).symm) ≪≫
    (R.commShiftIso d).app _ ≪≫ (shiftFunctor _ d).mapIso elem ≪≫
    ((DerivedCategory.singleFunctors D.subscheme.Modules).shiftIso d (1 - d) 1 (by omega)).app _

/-- Cutting by a regular section of the polarization increases the exponent in
the normalized dualizing module by one and reduces its cohomological shift by one. -/
private noncomputable def normalizedCutPolarization {k : Type u} [Field k] {W : Scheme.{u}}
    (s : W ⟶ Spec (.of k)) [IsProper s] (H : W.Modules) [Stacks.Ample.IsInvertibleModule W H]
    (t : H.sections) (reg : IsRegularSection W.sheaf.obj W.ringCatSheaf.property t) (d n : ℤ)
    (e : (dualizingComplexOverField s).obj ≅
      (DerivedCategory.singleFunctor W.Modules (-d)).obj (tensorPowModule W H n)) :
    let D := zeroScheme W H (t.eval (op ⊤))
    let L := (Scheme.Modules.pullback D.subschemeι).obj H
    letI : Stacks.Ample.IsInvertibleModule D.subscheme L := isInvertible_pullbackObj D.subschemeι H
    (dualizingComplexOverField (D.subschemeι ≫ s)).obj ≅
      (DerivedCategory.singleFunctor D.subscheme.Modules (1 - d)).obj (tensorPowModule D.subscheme L (1 + n)) := by
  let D := zeroScheme W H (t.eval (op ⊤))
  let i := D.subschemeι
  let L := (Scheme.Modules.pullback i).obj H
  letI : Stacks.Ample.IsInvertibleModule D.subscheme L := isInvertible_pullbackObj i H
  letI : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection W H t).2 reg
  let cut : H ≅ Stacks.Divisors.divisorSheaf D := invertibleSheafIsoZeroSchemeOfIsRegularSection H t reg
  let up : (Scheme.Modules.pullback i).obj (Stacks.Divisors.divisorSheaf D) ≅
      tensorPowModule D.subscheme L 1 :=
    (Scheme.Modules.pullback i).mapIso cut.symm ≪≫ (tensorPowModuleOneIso D.subscheme L).symm
  let twist : cutNormalTensor D (tensorPowModule W H n) ≅ tensorPowModule D.subscheme L (1 + n) :=
    whiskerRightIso up _ ≪≫ whiskerLeftIso _
      (Stacks.AlgebraicGeometry.HyperplaneTwistSequence.pullbackTensorPowModuleIntIso i H n) ≪≫
      tensorPowModuleAddIso D.subscheme L 1 n
  exact normalizedCartierCut s D (tensorPowModule W H n) d e ≪≫
    (DerivedCategory.singleFunctor D.subscheme.Modules (1 - d)).mapIso twist

/-- The normalized dualizing sheaf of a regular intersection of two fundamental
members is trivial over the original field, including for reducible or nonreduced cuts. -/
theorem regularPairDualizingTrivial {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [hX : IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H)) (t : H.sections)
    (regt : IsRegularSection X.sheaf.obj X.ringCatSheaf.property t) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let G := (Scheme.Modules.pullback D.subschemeι).obj H
    letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj D.subschemeι H
    ∀ z : G.sections, IsRegularSection D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.property z →
      let C := zeroScheme D.subscheme G (z.eval (op ⊤))
      Nonempty (dualizingSheafOverField (C.subschemeι ≫ D.subschemeι ≫ s) ≅
        SheafOfModules.unit C.subscheme.ringCatSheaf) := by
  intro D G z regz
  let C := zeroScheme D.subscheme G (z.eval (op ⊤))
  let L := (Scheme.Modules.pullback C.subschemeι).obj G
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj D.subschemeι H
  letI : Stacks.Ample.IsInvertibleModule C.subscheme L := isInvertible_pullbackObj C.subschemeι G
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated s
  letI : MMP.Mori.IsVariety k s := hX.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 hd
  let w := canonicalBundle s
  let twist : w ≅ tensorPowModule X H (-2) :=
    (ρ_ w).symm ≪≫ whiskerLeftIso w (tensorPowModuleZeroIso X H).symm ≪≫
    (recognitionCanonicalTensorPowerIso s hd H square 0).some
  let eX : (dualizingComplexOverField s).obj ≅
      (DerivedCategory.singleFunctor X.Modules (-3)).obj (tensorPowModule X H (-2)) :=
    (nonempty_relativeDualizingComplex_iso_and_relativeDualizingModule_iso_of_smooth s 3).1.some ≪≫
      (DerivedCategory.singleFunctor X.Modules (-3)).mapIso twist
  let eD := normalizedCutPolarization s H t regt 3 (-2) eX
  let eD' : (dualizingComplexOverField (D.subschemeι ≫ s)).obj ≅
      (DerivedCategory.singleFunctor D.subscheme.Modules (-2)).obj (tensorPowModule D.subscheme G (-1)) := by
    simpa only [D, G, show (1 : ℤ)-3 = -2 by decide, show (1 : ℤ) + -2 = -1 by decide] using eD
  let eC := normalizedCutPolarization (D.subschemeι ≫ s) G z regz 2 (-1) eD'
  exact ⟨(DerivedCategory.homologyFunctor C.subscheme.Modules (-1)).mapIso eC ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso C.subscheme.Modules (-1)).app _ ≪≫
    tensorPowModuleZeroIso C.subscheme L⟩

end FanoThreefolds

end

/-! ## Generation from a reduced regular pair -/

section


open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.ProjectiveFromSections (GeneratesStalks)
universe u

namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance generationCutReducedMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- A single reduced regular intersection of two fundamental members gives global
generation, even when the intersection has several irreducible components. -/
theorem recognitionGenerates_of_reducedRegularPair {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3)
    (t : H.sections) (ht : t.eval (op ⊤) ≠ 0) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let G := (Scheme.Modules.pullback D.subschemeι).obj H
    letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj D.subschemeι H
    ∀ z : G.sections, IsRegularSection D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.2 z →
      IsReduced (zeroScheme D.subscheme G (z.eval (op ⊤))).subscheme →
      GeneratesStalks (id : Γ(H, ⊤) → Γ(H, ⊤)) := by
  intro D G z reg reduced
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj D.subschemeι H
  let C := zeroScheme D.subscheme G (z.eval (op ⊤))
  let q := C.subschemeι ≫ D.subschemeι ≫ s
  let L := (Scheme.Modules.pullback C.subschemeι).obj G
  letI : IsReduced C.subscheme := reduced
  letI : IsProper q := inferInstanceAs (IsProper (C.subschemeι ≫ D.subschemeι ≫ s))
  letI : Stacks.Ample.IsInvertibleModule C.subscheme L := isInvertible_pullbackObj C.subschemeι G
  have first := recognitionFundamentalMemberRestriction s hd H ample square cube t ht
  have both := recognitionFundamentalIntersectionRestriction s hd H ample square cube t ht z reg
  obtain ⟨dimC, constants, h1, _, deg⟩ := recognitionRegularSectionCurve s hd H ample square cube t first.1 z reg
  have duality := regularPairDualizingTrivial s hd H square t first.1 z reg
  have ampleG : Scheme.Modules.IsAmple D.subscheme G :=
    Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion D.subschemeι H ample
  have ampleL : Scheme.Modules.IsAmple C.subscheme L :=
    Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion C.subschemeι G ampleG
  have gen := curveGenerates_of_trivialDualizing q dimC constants h1 duality L ampleL
    (show 2 ≤ invertibleCurveDegree k q dimC.le L by exact deg.ge.trans' (by decide : (2 : ℤ) ≤ 3))
  exact recognitionGenerates_of_member H _ first.2.2.1
    (recognitionGenerates_of_member G _ both.2.1.of_comp gen)

end FanoThreefolds

end

/-! ## Parity of mixed triple intersections -/

section


open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped Stacks.SmallDerivedModel
universe u
namespace FanoThreefolds

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

@[instance_reducible] noncomputable local instance generationParityMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

private abbrev CutPic (X : Scheme.{u}) := Stacks.SheafOfModules.PicardGroup X.presheaf X.ringCatIsSheaf

private noncomputable def repSum {X : Scheme.{u}} (a b : CutPic X) :
    picardRep a ⊗ picardRep b ≅ picardRep (a + b) :=
  ((Stacks.SheafOfModules.picardClass_eq_iff X.presheaf X.ringCatIsSheaf _ _
    (Stacks.SheafOfModules.isInvertible_schemeTensor X _ _ (isInvertible_picardRep a)
      (isInvertible_picardRep b)) (isInvertible_picardRep _)).mp
    (by
      exact (Stacks.SheafOfModules.picardClass_schemeTensor X _ _ (isInvertible_picardRep a)
        (isInvertible_picardRep b)).trans ((congrArg₂ (· + ·) (picardClass_picardRep a)
          (picardClass_picardRep b)).trans (picardClass_picardRep (a+b)).symm))).some

private noncomputable def repZero (X : Scheme.{u}) :
    picardRep (0 : CutPic X) ≅ SheafOfModules.unit X.ringCatSheaf :=
  ((Stacks.SheafOfModules.picardClass_eq_zero_iff X.presheaf X.ringCatIsSheaf _
    (isInvertible_picardRep (0 : CutPic X))).mp (picardClass_picardRep (0 : CutPic X))).some

private theorem repTwist {X : Scheme.{u}} (d : ℕ) (q : Fin d → CutPic X) (L : Fin d → X.Modules)
    [∀ j, Stacks.Ample.IsInvertibleModule X (L j)] (eL : ∀ j, L j ≅ picardRep (q j))
    (v : Fin d → Prop) [DecidablePred v] (F : X.Modules) (a : CutPic X) (e : F ≅ picardRep a) :
    Nonempty (twistedSheaf F L (fun j => if v j then 1 else 0) ≅
      picardRep (a + ∑ j, if v j then q j else 0)) := by
  induction d generalizing a F with
  | zero =>
    change Nonempty (F ≅ picardRep (a + ∑ j : Fin 0, if v j then q j else 0))
    exact ⟨e ≪≫ eqToIso (congrArg picardRep (by rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero]))⟩
  | succ d ih =>
    let b := if v 0 then q 0 else 0
    let N := F ⊗ Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2
      (L 0) (if v 0 then 1 else 0)
    have eN : N ≅ picardRep (a + b) := by
      by_cases h : v 0
      · simp only [N, b, if_pos h]
        exact whiskerRightIso e _ ≪≫ whiskerLeftIso _ (Stacks.SheafOfModules.Invertible.tensorPowerOneIso
          X.presheaf X.ringCatSheaf.2 _ ≪≫ eL 0) ≪≫ repSum _ _
      · simp only [N, b, if_neg h]
        exact ρ_ F ≪≫ e ≪≫ eqToIso (congrArg picardRep (add_zero a).symm)
    obtain ⟨z⟩ := ih (fun i => q i.succ) (fun i => L i.succ) (fun i => eL i.succ)
      (fun i => v i.succ) N (a + b) eN
    exact ⟨eqToIso (twistedSheaf_succ_eq F L _) ≪≫ z ≪≫ eqToIso
      (congrArg picardRep (by rw [Fin.sum_univ_succ, ← add_assoc]))⟩

private noncomputable def repEuler {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (a : CutPic X) : ℤ :=
  @eulerCharacteristic k _ X s _ (picardRep a)
    (AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s _)

private theorem repSerre {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    [IsProjectiveVariety k s] [Smooth s] (hd : topologicalKrullDim X = 3) (a b : CutPic X)
    (w : canonicalBundle s ≅ picardRep (a+b)) : repEuler s a = -repEuler s b := by
  let E := picardRep (-a)
  let G := picardRep a
  let N := picardRep b
  letI : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u,u,u} E :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree E 1
  let eG : G ≅ sheafDual E := Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf
    X.presheaf X.ringCatSheaf.2 E G (repSum (-a) a ≪≫ eqToIso (congrArg picardRep (neg_add_cancel a)) ≪≫ repZero X)
  let eN : canonicalBundle s ⊗ E ≅ N := whiskerRightIso w E ≪≫ repSum (a+b) (-a) ≪≫
    eqToIso (congrArg picardRep (show (a+b) + -a = b from
      (congrArg (fun c => c + -a) (add_comm a b)).trans
        ((add_assoc b a (-a)).trans ((congrArg (fun c => b+c) (add_neg_cancel a)).trans (add_zero b)))))
  let dg (F : X.Modules) (i : ℤ) := Stacks.Duality.derivedCohomologyOverField s
    ((DerivedCategory.singleFunctor X.Modules 0).obj F) i
  let dgIso {F J : X.Modules} (iso : F ≅ J) (i : ℤ) : dg F i ≅ dg J i :=
    (derivedGlobalSectionsOver s ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} k) i).mapIso
      ((DerivedCategory.singleFunctor X.Modules 0).mapIso iso)
  have rank (i j : ℕ) (eij : i+j=3) :
      Module.finrank k (cohomologyOverField k s G i) = Module.finrank k (cohomologyOverField k s N j) := by
    obtain ⟨e⟩ := MMP.Mori.nonempty_linearEquiv_dual_exteriorPower_tensor s
      ((MMP.Mori.isSmoothScheme_iff s).2 inferInstance) 3 hd E (i : ℤ)
    have h : (3:ℤ) - (i:ℤ) = (j:ℤ) := by omega
    have eq : Module.finrank k (dg (sheafDual E) i) =
        Module.finrank k (dg (canonicalBundle s ⊗ E) j) := by
      rw [← h]
      exact e.finrank_eq.trans Subspace.dual_finrank_eq
    exact (Stacks.Duality.cohomologyOverFieldLinearEquivDerivedCohomologyOverField k s G i).finrank_eq.trans
      ((dgIso eG i).toLinearEquiv.finrank_eq.trans (eq.trans ((dgIso eN j).toLinearEquiv.finrank_eq.trans
        (Stacks.Duality.cohomologyOverFieldLinearEquivDerivedCohomologyOverField k s N j).finrank_eq.symm)))
  have truncate (p : CutPic X) : repEuler s p = ∑ i ∈ Finset.range 4, (-1 : ℤ)^i *
      (Module.finrank k (cohomologyOverField k s (picardRep p) i) : ℤ) := by
    rw [repEuler, eulerCharacteristic_eq_finsum]
    apply finsum_eq_sum_of_support_subset
    intro i hi
    by_contra h
    apply hi
    have big : 3 < i := by
      have hi' : 4 ≤ i := by simpa using h
      omega
    letI : Subsingleton (cohomologyOverField k s (picardRep p) i) := ModuleCat.subsingleton_of_isZero
      (isZero_cohomologyOverField_of_topologicalKrullDim_le' k s _ hd.le big)
    simp [Module.finrank_zero_of_subsingleton]
  rw [truncate, truncate]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    one_mul, neg_one_mul]
  have h0 := rank 0 3 rfl
  have h1 := rank 1 2 rfl
  have h2 := rank 2 1 rfl
  have h3 := rank 3 0 rfl
  dsimp [G,N] at h0 h1 h2 h3
  push_cast
  norm_num at *
  omega

private theorem evenCube (f : Finset (Fin 3) → ℤ) (hf : ∀ T, f Tᶜ = -f T) :
    Even (∑ T, (-1 : ℤ)^(3-T.card) * f T) := by
  classical
  have u : (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0,1}, {0,2}, {1,2}, Finset.univ} := by decide
  have h0 := hf ∅
  have h1 := hf {0}
  have h2 := hf {1}
  have h3 := hf {2}
  rw [show ({0} : Finset (Fin 3))ᶜ = {1,2} by decide] at h1
  rw [show ({1} : Finset (Fin 3))ᶜ = {0,2} by decide] at h2
  rw [show ({2} : Finset (Fin 3))ᶜ = {0,1} by decide] at h3
  simp only [Finset.compl_empty] at h0
  refine ⟨f {0} + f {1} + f {2} - f ∅, ?_⟩
  rw [u]
  simp (disch := decide) [Finset.sum_insert, h0, h1, h2, h3, Finset.card_univ]
  <;> ring

/-- In dimension three the mixed intersection of three line-bundle classes whose
sum represents the canonical bundle is even. Their negatives consequently have
even intersection as well. -/
theorem even_picardIntersection_of_sum_canonical {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (hd : topologicalKrullDim X = 3)
    (q : Fin 3 → Stacks.SheafOfModules.PicardGroup X.presheaf X.ringCatIsSheaf)
    (w : Nonempty (canonicalBundle s ≅ picardRep (∑ i, q i))) :
    Even (picardIntersection k s (𝟙 X) 3 hd.le q) := by
  classical
  let L (j : Fin 3) := (Scheme.Modules.pullback (𝟙 X)).obj (picardRep (q j))
  letI (j : Fin 3) : Stacks.Ample.IsInvertibleModule X (L j) := isInvertible_pullbackObj _ _
  let χ (T : Finset (Fin 3)) := repEuler s (∑ i ∈ T, q i)
  have val (T : Finset (Fin 3)) :
      @eulerCharacteristic k _ X (𝟙 X ≫ s) _ (twistedSheaf (SheafOfModules.unit X.ringCatSheaf)
        L (fun j => if j ∈ T then 1 else 0))
        (isCoherent_twistedSheafUnitPullback k s (𝟙 X) (fun j => picardRep (q j)) _) = χ T := by
    obtain ⟨e⟩ := repTwist 3 q L (fun j => (Scheme.Modules.pullbackId X).app (picardRep (q j)))
      (fun j => j ∈ T) _ 0 (repZero X).symm
    have eq : (0 : CutPic X) + ∑ j, (if j ∈ T then q j else 0) = ∑ i ∈ T, q i := by
      rw [zero_add, ← Finset.sum_filter]
      simp
    letI := isCoherent_twistedSheafUnitPullback k s (𝟙 X) (fun j => picardRep (q j))
      (fun j => if j ∈ T then 1 else 0)
    letI := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s (picardRep (∑ i ∈ T, q i))
    exact (eulerCharacteristic_eq_of_iso k (𝟙 X ≫ s) (e ≪≫ eqToIso (congrArg picardRep eq))).trans
      (by simp [χ, repEuler])
  have value : picardIntersection k s (𝟙 X) 3 hd.le q =
      ∑ T : Finset (Fin 3), (-1 : ℤ)^(3-T.card) * χ T := by
    rw [picardIntersection_apply, intersectionNumber_eq_sum_eulerCharacteristic]
    exact Finset.sum_congr rfl fun T _ => congrArg ((-1 : ℤ)^(3-T.card) * ·) (val T)
  rw [value]
  exact evenCube χ (fun T => repSerre s hd _ _ (w.some ≪≫
    eqToIso (congrArg picardRep (Finset.sum_compl_add_sum T q).symm)))

/-- When the three classes instead sum to the anticanonical class, negating
all three reduces the assertion to the canonical case. -/
theorem even_picardIntersection_of_neg_sum_canonical {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (hd : topologicalKrullDim X = 3)
    (q : Fin 3 → Stacks.SheafOfModules.PicardGroup X.presheaf X.ringCatIsSheaf)
    (w : Nonempty (canonicalBundle s ≅ picardRep (-(∑ i, q i)))) :
    Even (picardIntersection k s (𝟙 X) 3 hd.le q) := by
  let B := picardIntersection k s (𝟙 X) 3 hd.le
  have e := even_picardIntersection_of_sum_canonical s hd (fun i => -q i)
    ⟨w.some ≪≫ eqToIso (congrArg picardRep (show -(∑ i, q i) = ∑ i, -q i by
      rw [Finset.sum_neg_distrib]))⟩
  have scale : B (fun i => -q i) = -B q := by
    calc
      B (fun i => -q i) = B (fun i => (-1 : ℤ) • q i) :=
        congrArg B (funext fun i => (neg_one_zsmul (q i)).symm)
      _ = -B q := by simpa using B.map_smul_univ (fun _ => (-1 : ℤ)) q
  change Even (B (fun i => -q i)) at e
  simpa [scale] using e

end FanoThreefolds

end
