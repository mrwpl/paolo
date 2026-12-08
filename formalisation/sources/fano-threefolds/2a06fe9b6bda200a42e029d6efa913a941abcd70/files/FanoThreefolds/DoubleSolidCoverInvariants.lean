import FanoThreefolds.DoubleSolidPullbackTwists
import FanoThreefolds.DoubleCoverAlgebraCore
import StacksFrontier.AlgebraicGeometry.AffineMorphismEuler.Basic
import StacksFrontier.AlgebraicGeometry.EulerCharDirectSum.Basic
import StacksFrontier.AlgebraicGeometry.ProjectionFormula.HigherDirectImage
import FanoThreefolds.DoubleSolidGenerationDegree
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.ModuleFacts
import StacksFrontier.AlgebraicGeometry.StrictTransformFittingRank.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFree.GenericRank
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DominantPullback
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.Basic
import FanoThreefolds.CubicIndex
import FanoThreefolds.CubicNumericalPicard
import FanoThreefolds.TensorSquareCube

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistTensorIsoTwist)
open Stacks.ProjectionFormula (tensorRightInvertible pushforwardTensorRightNatIso)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra FanoThreefolds.doubleSolidTwistInvertible
attribute [local instance] FanoThreefolds.doubleSolidCyclicLineInvertible FanoThreefolds.doubleSolidPullTwist_invertible

namespace FanoThreefolds

/-- Splitting of every twisted direct image as two twists on the original projective
space. This includes negative powers and holds for singular branch divisors. -/
noncomputable def doubleSolid_twistPushforward {k : Type u} [Field k]
    (F : polyGrading k 3 4) (n : ℤ) :
    let π := quarticDoubleProjection F
    (Scheme.Modules.pushforward π).obj (doubleSolidPullTwist π n) ≅
      doubleSolidTwist k n ⊞ doubleSolidTwist k (n-2) := by
  intro π
  let N := doubleSolidTwist k (-2)
  let σ := doubleSolidQuarticPairing F
  letI : IsAffineHom π := MMP.Mori.isAffineHom_cyclicCoverToBase N 2 σ
  simpa only [show (-2 : ℤ) + n = n - 2 by omega] using
    doubleSolidPushforwardTwistIso π (-2) n (doubleCoverPushforwardIso N σ)

/-- The affine projection and its direct-image splitting compute the actual
cohomology vector spaces over the coefficient field. -/
theorem doubleSolid_twist_cohomology {k : Type u} [Field k] (F : polyGrading k 3 4) (n : ℤ) (q : ℕ) :
    let π := quarticDoubleProjection F
    let p := projToSpecCoeff k 3
    Nonempty (cohomologyOverField k (π ≫ p) (doubleSolidPullTwist π n) q ≃ₗ[k]
      cohomologyOverField k p (doubleSolidTwist k n) q × cohomologyOverField k p (doubleSolidTwist k (n-2)) q) := by
  intro π p
  letI : IsAffineHom π := MMP.Mori.isAffineHom_cyclicCoverToBase (doubleSolidTwist k (-2)) 2 (doubleSolidQuarticPairing F)
  let L := doubleSolidPullTwist π n
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible (QuarticDoubleCover F).presheaf
      (QuarticDoubleCover F).ringCatSheaf.2 L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 (doubleSolidPullTwist_invertible π n)
  letI : L.IsQuasicoherent := isQuasicoherent_of_isInvertible L
  obtain ⟨sum⟩ := nonempty_cohomologyOverField_biprod_linearEquiv k p
    (doubleSolidTwist k n) (doubleSolidTwist k (n-2)) q
  exact ⟨((cohomologyOverFieldPushforwardIsoOfIsAffineHom k π p L q ≪≫
    cohomologyOverFieldIso k p (doubleSolid_twistPushforward F n) q).toLinearEquiv).trans sum⟩

end FanoThreefolds

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra FanoThreefolds.doubleSolidCyclicLineInvertible
attribute [local instance] FanoThreefolds.doubleSolidTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

namespace FanoThreefolds

private noncomputable local instance solidRankBiproducts (X : Scheme.{u}) : HasBinaryBiproducts X.Modules :=
  HasBinaryBiproducts.of_hasBinaryProducts

/-- The finite flat morphism of a native quartic cover has constant rank two, including
over the branch. It is the rank of the actual pushforward as a locally free module. -/
theorem doubleSolid_cover_rank_two {k : Type u} [Field k] (F : polyGrading k 3 4) :
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank (quarticDoubleProjection F) 2 := by
  let P := DoubleSolidBase k
  let O : P.Modules := _root_.SheafOfModules.unit P.ringCatSheaf
  let N := doubleSolidTwist k (-2)
  let σ := doubleSolidQuarticPairing F
  let π := quarticDoubleProjection F
  have hO := (Stacks.Chow.GenuineChern.isInvertible_iff_isFiniteLocallyFreeOfRank_one O).1
    ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ O).1
      (Stacks.SheafOfModules.isInvertible_unit P.presheaf P.ringCatIsSheaf))
  have hN := (Stacks.Chow.GenuineChern.isInvertible_iff_isFiniteLocallyFreeOfRank_one N).1
    (doubleSolidCyclicLineInvertible k)
  have hr := Stacks.Chow.GenuineChern.isFiniteLocallyFreeOfRank_of_shortExact
    (ShortComplex.mk (biprod.inl : O ⟶ O ⊞ N) (biprod.snd : O ⊞ N ⟶ N) (by simp))
    (ShortComplex.Splitting.ofHasBinaryBiproduct O N).shortExact 1 1 hO hN
  exact (Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff π 2).2
    ⟨MMP.Mori.isAffineHom_cyclicCoverToBase N 2 σ,
    Stacks.StrictTransformFittingRank.isFiniteLocallyFreeOfRank_of_iso
      (doubleCoverPushforwardIso N σ).symm 2 hr⟩

/-- The degree-two finite projection multiplies the actual hyperplane cube of P³ by two. -/
theorem doubleSolid_cover_cube {k : Type u} [Field k] (F : polyGrading k 3 4)
    [IsIntegral (QuarticDoubleCover F)] [IsProper (quarticDoubleProjection F ≫ projToSpecCoeff k 3)]
    (dim : topologicalKrullDim (QuarticDoubleCover F) = 3) :
    selfIntersectionNumber k (quarticDoubleProjection F ≫ projToSpecCoeff k 3) (𝟙 _) 3 dim.le
      ((Scheme.Modules.pullback (quarticDoubleProjection F)).obj (doubleSolidTwist k 1)) = 2 := by
  let P := DoubleSolidBase k
  let N := doubleSolidTwist k (-2)
  let π := quarticDoubleProjection F
  let p := projToSpecCoeff k 3
  let σ := doubleSolidQuarticPairing F
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 3
  letI : IsFinite π := MMP.Mori.isFinite_cyclicCoverToBase N 2 σ (by decide)
  letI : Surjective π := MMP.Mori.surjective_cyclicCoverToBase N 2 σ (by decide)
  letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2 := doubleSolid_cover_rank_two F
  have pdim : topologicalKrullDim P = 3 :=
    Stacks.ProjectiveSpace.topologicalKrullDim_proj_fin k (r := 4) (by decide)
  have deg := Stacks.Morphisms.eq_degreeOver_of_isFiniteLocallyFreeOfRank π 2
  calc
    _ = (degreeOver π : ℤ) * selfIntersectionNumber k p (𝟙 _) 3 pdim.le (doubleSolidTwist k 1) :=
      selfIntersectionNumber_pullback_of_isDominant k (π ≫ p) p π rfl 3 dim pdim _
    _ = 2 := by rw [← deg, doubleSolidBase_hyperplaneCube k pdim]; decide

end FanoThreefolds

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.SheafOfModules (schemeTensor schemeTensorPower)
universe u

namespace FanoThreefolds

@[instance_reducible] noncomputable local instance solidNumericalMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- At degree two an actual tensor square has volume sixteen and has no higher positive root.
This calculation does not use the Picard group of a quartic double solid. -/
theorem doubleSolid_volume_and_index {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : topologicalKrullDim X ≤ 3)
    (H A : X.Modules) [hH : Stacks.Ample.IsInvertibleModule X H] [hA : Stacks.Ample.IsInvertibleModule X A]
    (square : A ≅ H ⊗ H) (degree : selfIntersectionNumber k s (𝟙 X) 3 d H = 2) :
    selfIntersectionNumber k s (𝟙 X) 3 d A = 16 ∧
    ∃ h : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H,
      Nonempty (A ≅ schemeTensorPower X H h 2) ∧
      ∀ r : ℤ, 0 < r → ∀ (L : X.Modules) (i : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L),
        Nonempty (A ≅ schemeTensorPower X L i r) → r ≤ 2 := by
  have volume : selfIntersectionNumber k s (𝟙 X) 3 d A = 16 := by
    rw [cube_of_tensorSquare s d H A square, degree]
    decide
  have iH := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry X.presheaf X.ringCatIsSheaf H).2 hH
  have iA := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry X.presheaf X.ringCatIsSheaf A).2 hA
  have twice : X.picardClass A iA = (2 : ℤ) • X.picardClass H iH := calc
    X.picardClass A iA = X.picardClass (schemeTensor X H H)
        (Stacks.SheafOfModules.isInvertible_schemeTensor X H H iH iH) := (X.picardClass_eq_iff _ _ _ _).2 ⟨square⟩
    _ = X.picardClass H iH + X.picardClass H iH := Stacks.SheafOfModules.picardClass_schemeTensor X H H iH iH
    _ = _ := (two_zsmul _).symm
  refine ⟨volume, iH, (tensorPowerIso_iff_picardClass_eq_zsmul A H iA iH 2).2 twice, ?_⟩
  intro r _ L i root
  letI : Stacks.Ample.IsInvertibleModule X L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry X.presheaf X.ringCatIsSheaf L).1 i
  have relation := (tensorPowerIso_iff_picardClass_eq_zsmul A L iA i r).1 root
  have div : r ^ 3 ∣ (16 : ℤ) :=
    ⟨selfIntersectionNumber k s (𝟙 X) 3 d L, volume.symm.trans (cube_of_picardClass_eq_zsmul s d A L r relation)⟩
  have bound := Int.le_of_dvd (by decide : 0 < (16 : ℤ)) div
  by_contra! hr
  have hr' : (3 : ℤ) ≤ r := by omega
  exact (by decide : ¬ (3 : ℤ)^3 ≤ 16) ((pow_le_pow_left₀ (by decide : 0 ≤ (3 : ℤ)) hr' 3).trans bound)

/-- The nonzero integral cubic intersection detects any multiple of the hyperplane class.
Together with generation this gives both the integral Picard group and the numerical Picard number. -/
theorem doubleSolid_picard_of_generates {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} [IsIntegral X] (s : X ⟶ Spec (.of k)) [IsProper s] (dim : topologicalKrullDim X = 3)
    (H : X.Modules) [i : Stacks.Ample.IsInvertibleModule X H] (ample : Scheme.Modules.IsAmple X H)
    (degree : selfIntersectionNumber k s (𝟙 X) 3 dim.le H = 2)
    (h : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
    (generates : Function.Surjective (zmultiplesHom X.picardGroup (X.picardClass H h))) :
    Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H h)) ∧ MMP.Mori.picardNumber s = 1 := by
  let c := X.picardClass H h
  let B := picardIntersection k s (𝟙 X) 3 dim.le
  let f := B.toLinearMap (fun _ => c) 0
  have hc : B (fun _ => c) = 2 := (picardIntersection_picardClass k s (𝟙 X) 3 dim.le (fun _ => H)).trans degree
  have evaluates : f c = 2 := by simpa [f, MultilinearMap.toLinearMap_apply, Function.update_eq_self] using hc
  have injects : Function.Injective (zmultiplesHom X.picardGroup c) := by
    intro n m eq
    change n • c = m • c at eq
    have hnm : n * 2 = m * 2 := by simpa [map_zsmul, evaluates, zsmul_eq_mul] using congrArg f eq
    omega
  obtain ⟨C⟩ := exists_properCurve_of_dim_three s dim
  exact ⟨⟨injects, generates⟩, picardNumber_one_of_ample_picardGenerator s H C ample generates⟩

end FanoThreefolds

end

