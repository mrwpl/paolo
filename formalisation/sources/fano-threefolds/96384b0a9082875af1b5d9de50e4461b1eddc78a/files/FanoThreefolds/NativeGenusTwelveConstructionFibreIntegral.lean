import FanoThreefolds.ClaudeDeformationInvariantsUnit37
import FanoThreefolds.APIGenusThreeDeformationUnit01
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.NormalBase
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.PositivityZeroDim
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.GlobalFunctions
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.FlatCodimensionZero
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AmpleSmoothIrreducible
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.HypersurfaceCohomology
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GeometricallyConnectedFibres
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportClopen

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open AlgebraicGeometry.ProperFlatFibreEulerCharacteristic
open FanoThreefolds.PanelE.API20261208 FanoThreefolds.PanelF.Claude20261208
universe u
namespace FanoThreefolds.PanelE.GenusTwelve.Family

variable {k : Type u} [Field k] [IsAlgClosed k] {Y S X : Scheme.{u}}
    {f : Y ⟶ S} {p : Spec (.of k) ⟶ S} {a : X ⟶ Y} {s : X ⟶ Spec (.of k)}

/-- On an integral base the generic fibre has at most as many global
functions as the marked integral fibre. Openness supplies the opposite bound. -/
theorem generic_constants [IsIntegral S] [Smooth f] [IsProper f] [IsIntegral X]
    (sq : IsPullback a s f p) :
    IsIso ((Scheme.ΓSpecIso (S.residueField (genericPoint S))).inv ≫
      (f.fiberToSpecResidueField (genericPoint S)).appTop) := by
  let η := genericPoint S
  let O := SheafOfModules.unit Y.ringCatSheaf
  let ff := isFlatFamily_of_isInvertible₃₆ f (finitePresentation_of_isProper₃₆ f) O
    (Stacks.SheafOfModules.isInvertible_unit Y.presheaf Y.ringCatIsSheaf)
  let y := p (IsLocalRing.closedPoint k)
  letI : IsProper s := MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance
  have one : FibreBetti.fibreBetti f O 0 y = 1 :=
    (fibreBetti_fieldPoint₃₆ ff p s a sq 0 (IsLocalRing.closedPoint k)).trans
      ((finrank_cohomologyOverField_congr₃₇ s (pullbackObjUnitIsoUnit a) 0).trans
        (recognitionConstantRank s))
  letI := ff.isFinitePresentation
  have usc := (FibreBetti.fibreBetti_baseChange_upperSemicontinuous_isLocallyConstructible f
    ff.finitePresentation O ff.isFlatOver 0).2.1
  obtain ⟨U,hu,opn,mem⟩ := eventually_nhds_iff.mp
    (usc y 2 (show FibreBetti.fibreBetti f O 0 y < 2 by rw [one]; decide))
  have bound : FibreBetti.fibreBetti f O 0 η < 2 :=
    hu η ((genericPoint_specializes y).mem_open opn mem)
  let g := f.fiberToSpecResidueField η
  let b := f.fiberι η
  have cart : IsPullback b g f (S.fromSpecResidueField η) := IsPullback.of_hasPullback _ _
  have cmp : FibreBetti.fibreBetti f O 0 η = Module.finrank (S.residueField η)
      (cohomologyOverField (S.residueField η) g
        (SheafOfModules.unit (f.fiber η).ringCatSheaf) 0) :=
    (fibreBetti_eq_finrank_cohomologyOverField ff η g b cart 0).trans
      (finrank_cohomologyOverField_congr₃₇ g (pullbackObjUnitIsoUnit b) 0)
  let x := a (genericPoint X)
  have hit : η ∈ Set.range f :=
    (genericPoint_specializes (f x)).mem_open f.isOpenMap.isOpen_range ⟨x,rfl⟩
  obtain ⟨t,ht⟩ := hit
  letI : Nonempty (f.fiber η) := ⟨(f.fiberHomeo η).symm ⟨t,ht⟩⟩
  letI : IsProper g := MorphismProperty.of_isPullback (P := @IsProper) cart inferInstance
  have pos := finrank_cohomologyOverField_unit_zero_pos (S.residueField η) g
  apply isIso_globalSections_of_finrank_cohomologyOverField_unit_zero_eq_one g
  rw [cmp] at bound
  exact Nat.le_antisymm (Nat.le_of_lt_succ bound) pos

/-- Stein factorization on the normal open of the parameter line propagates
connectedness from the one marked integral fibre to every geometric fibre. -/
theorem connected_family {U : (parameterLine k).Opens}
    {r : Spec (.of k) ⟶ U.toScheme} {g : Y ⟶ U.toScheme}
    [IsIntegral U.toScheme] [Smooth g] [IsProper g] [IsIntegral X]
    (sq : IsPullback a s g r) : GeometricallyConnected g := by
  letI : Smooth (lineToField k) := lineToField_smooth
  letI := isNormal_of_smooth_over_field (U.ι ≫ lineToField k)
  letI := isNormal_of_smooth_over_field (g ≫ U.ι ≫ lineToField k)
  refine Stacks.SteinFactorization.geometricallyConnected_of_isNormal g ?_ (generic_constants sq)
  intro x hx
  have h := mem_genericPoints_of_flat g hx
  rwa [genericPoints_eq_singleton] at h

/-- Integral smooth threefold structure for any chosen model of a fibre. -/
theorem integral_fibre [GeometricallyConnected f] [SmoothOfRelativeDimension 3 f]
    (sq : IsPullback a s f p) :
    IsIntegral X ∧ Smooth s ∧ topologicalKrullDim X = 3 := by
  have conn : GeometricallyConnected s := by
    apply (GeometricallyConnected.iff_geometricallyConnected_fiber s).2
    intro x
    rw [geometricallyConnected_iff_numGeometricConnectedComponents_eq_one,
      numGeometricConnectedComponents_eq_of_isPullback f s a p sq,Function.comp_apply,
      ← geometricallyConnected_iff_numGeometricConnectedComponents_eq_one]
    exact (GeometricallyConnected.iff_geometricallyConnected_fiber f).1 inferInstance (p x)
  letI cx : ConnectedSpace X := (geometricallyConnected_iff_connectedSpace k s).1 conn
  letI : Nonempty X := cx.toNonempty
  letI : SmoothOfRelativeDimension 3 s :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 3).of_isPullback sq inferInstance
  letI := SmoothOfRelativeDimension.smooth 3 s
  exact ⟨Stacks.Chow.isIntegral_of_connectedSpace_of_smooth s,inferInstance,
    topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 3 s⟩

end FanoThreefolds.PanelE.GenusTwelve.Family
