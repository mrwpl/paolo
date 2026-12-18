import FanoThreefolds.DoubleSolidGeneration
import FanoThreefolds.DoubleSolidGenerationDegree
import FanoThreefolds.DoubleSolidGenerationMorphism
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.FiniteOfAmplePullback
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFree.GenericRank
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.StalkDimension
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.UniversallyCatenaryExamples
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothOfRelativeDimension
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DominantPullback
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FiniteFlat
import StacksFrontier.RingTheory.Flat.MiracleFlatness

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible doubleSolidTwistInvertible MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

@[instance_reducible] noncomputable local instance solidGenerationFiniteMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- The closed fibre of a quasi-finite local ring map is nonzero and Artinian.
The quotient used by miracle flatness is the actual residue-field tensor product. -/
private theorem localFiniteFiberDimension {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [Algebra.QuasiFinite R S] : ringKrullDim (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S)) = 0 := by
  let m := IsLocalRing.maximalIdeal R
  let I := m.map (algebraMap R S)
  have hI : I ≤ IsLocalRing.maximalIdeal S := Ideal.map_le_iff_le_comap.mpr
    (IsLocalRing.maximalIdeal_comap (algebraMap R S)).ge
  letI : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal S).ne_top hI)
  let e : m.Fiber S ≃ₐ[R] S ⧸ I :=
    (Algebra.TensorProduct.congr (.symm <| .ofBijective _
      (Ideal.bijective_algebraMap_quotient_residueField m)) .refl).trans <|
    (Algebra.TensorProduct.comm _ _ _).trans
      ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot S m).symm.restrictScalars _)
  letI : IsArtinianRing (S ⧸ I) := e.toRingEquiv.isArtinianRing
  exact ringKrullDimZero_iff_ringKrullDim_eq_zero.mp
    (isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mp (inferInstanceAs (IsArtinianRing (S ⧸ I)))).2

/-- Miracle flatness for a finite dominant map between two integral regular varieties,
using equality of stalk dimensions over a universally catenary target. -/
theorem doubleSolidFlat_of_finiteDominant {k : Type u} [Field k] {X Y : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (t : Y ⟶ Spec (.of k))
    [IsIntegral X] [IsIntegral Y] [LocallyOfFiniteType s] [LocallyOfFiniteType t]
    (f : X ⟶ Y) [IsFinite f] [IsDominant f]
    (regX : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x))
    (regY : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)) : Flat f := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian t
  have catenary := Scheme.isUniversallyCatenary_of_locallyOfFiniteType_over_field k t
  rw [Flat.iff_flat_stalkMap]
  intro x
  letI : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  letI := regY (f x)
  letI := regX x
  letI : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  letI : Algebra.QuasiFinite (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := by
    have finiteAt : (f.stalkMap x).hom.QuasiFinite := f.quasiFiniteAt x
    rwa [← RingHom.algebraMap_toAlgebra (f.stalkMap x).hom, RingHom.quasiFinite_algebraMap] at finiteAt
  have cm := (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
    (X.presheaf.stalk x)).2
  change Module.Flat _ _
  apply Module.Flat.of_isMaximalCohenMacaulay_of_ringKrullDim_eq_add cm
  rw [localFiniteFiberDimension, add_zero]
  exact ringKrullDim_stalk_eq_of_locallyQuasiFinite f catenary x

/-- The four generating sections define a finite flat double cover of the original
polynomial projective three-space, and give every linear form on the source. -/
theorem exists_completeDoubleSolidMap {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 2) :
    ∃ π : X ⟶ DoubleSolidBase k, HasCompleteDoubleSolidMap s H π := by
  obtain ⟨π, tri, ⟨pol⟩, complete⟩ := doubleSolidCompleteMorphism s H
    (doubleSolidSectionCount s hd H ample square cube) (doubleSolidGlobalGeneration s hd H ample square cube)
  let P := DoubleSolidBase k
  let p := projToSpecCoeff k 3
  let L := doubleSolidTwist k 1
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 3
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 3
  letI : P.IsSeparated := ⟨by rw [← Limits.terminal.comp_from p]; infer_instance⟩
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  letI : IsProper (π ≫ p) := by rw [tri]; infer_instance
  letI : IsProper π := IsProper.of_comp π p
  letI : Stacks.Ample.IsInvertibleModule P L := doubleSolidTwistInvertible k 1
  letI : Stacks.Ample.IsInvertibleModule X ((Scheme.Modules.pullback π).obj L) := isInvertible_pullbackObj π L
  letI : IsFinite π := isFinite_of_isAmple_tensorPowModule π H
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).1 ample) L 1 (by decide)
    (pol ≪≫ (Stacks.Ample.tensorPowModuleOneIso X H).symm)
  have dimP : topologicalKrullDim P = 3 := Stacks.ProjectiveSpace.topologicalKrullDim_proj_fin k (r := 4) (by decide)
  have pullCube : selfIntersectionNumber k s (𝟙 X) 3 hd.le ((Scheme.Modules.pullback π).obj L) = 2 :=
    (intersectionNumber_eq_of_forall_iso k s (𝟙 X) 3 hd.le (fun _ => (Scheme.Modules.pullback π).obj L)
      (fun _ => H) (fun _ => ⟨pol⟩)).trans cube
  letI : IsDominant π := by
    by_contra notDominant
    have zero := selfIntersectionNumber_pullback_eq_zero_of_not_isDominant k s p π tri 3
      notDominant (by decide) hd.le dimP L
    omega
  have degreeValue := selfIntersectionNumber_pullback_of_isDominant k s p π tri 3 hd dimP L
  have unitCube := doubleSolidBase_hyperplaneCube k dimP
  change selfIntersectionNumber k p (𝟙 _) 3 dimP.le L = 1 at unitCube
  rw [pullCube, unitCube, mul_one] at degreeValue
  have degree : degreeOver π = 2 := by exact_mod_cast degreeValue.symm
  letI : SmoothOfRelativeDimension 3 p :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff k 3
  letI : Smooth p := SmoothOfRelativeDimension.smooth (n := 3) (f := p)
  letI : Flat π := doubleSolidFlat_of_finiteDominant s p π (isRegularLocalRing_stalk_of_smooth_over_field s)
    (isRegularLocalRing_stalk_of_smooth_over_field p)
  letI : Stacks.Morphisms.IsFiniteLocallyFree π :=
    (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation π).2
      ⟨inferInstance, inferInstance, inferInstance⟩
  have rank := Stacks.Morphisms.isFiniteLocallyFreeOfRank_degreeOver π
  rw [degree] at rank
  exact ⟨π, tri, ⟨pol⟩, complete, inferInstance, inferInstance, rank⟩

end FanoThreefolds
