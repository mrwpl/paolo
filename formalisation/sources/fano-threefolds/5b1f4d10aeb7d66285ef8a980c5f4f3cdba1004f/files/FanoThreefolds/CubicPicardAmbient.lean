import FanoThreefolds.CubicAdjunction
import FanoThreefolds.CubicPicardRestriction
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.UFDExtensionInvertibleGlobal
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeIdealSheaf
import StacksFrontier.AlgebraicGeometry.Picard.GaloisDescent.Pullback
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.Basic
import StacksFrontier.AlgebraicGeometry.Properties.CohenMacaulayCharacterization
import StacksFrontier.AlgebraicGeometry.Variety.Projective.RegularProjectiveSpace
import StacksFrontier.RingTheory.CohenMacaulay.Witnesses
import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection twistingSheaf)
open Stacks.Picard (schemePullbackClass picardRepresentative classOf_picardRepresentative
  pullbackClass_classOf)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds

/-- The two public constructions of pullback on Picard classes agree. -/
theorem schemePullbackClass_eq_pullbackPicardHom {X Y : Scheme.{u}} (j : X ⟶ Y)
    (c : Y.picardGroup) : schemePullbackClass j c = Stacks.SheafOfModules.pullbackPicardHom j c := by
  obtain ⟨L, hL, rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq Y.presheaf Y.ringCatIsSheaf c
  exact (pullbackClass_classOf j.toLRSHom.toShHom L hL).trans
    (Stacks.SheafOfModules.pullbackPicardHom_picardClass j L hL).symm

/-- On a Noetherian scheme, invertible modules extend across a complement with factorial
local rings. This is the Picard-class form of the geometric extension theorem. -/
theorem surjective_open_picard_of_factorial_complement {P : Scheme.{u}} [IsNoetherian P]
    (U : P.Opens) (hfactorial : ∀ x : P, x ∉ U → UniqueFactorizationMonoid (P.presheaf.stalk x)) :
    Function.Surjective (schemePullbackClass U.ι) := by
  intro c
  let N := (picardRepresentative U.toScheme.toRingedSpace c).obj
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible U.toScheme.sheaf.obj
      U.toScheme.ringCatSheaf.property N :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ N).mp
      (picardRepresentative U.toScheme.toRingedSpace c).property
  obtain ⟨M, hM, ⟨e⟩⟩ := exists_isInvertible_pullback_iso_of_uniqueFactorization U N hfactorial
  let hinv := Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry P.presheaf P.ringCatIsSheaf M hM
  refine ⟨P.picardClass M hinv, (pullbackClass_classOf U.ι.toLRSHom.toShHom M hinv).trans ?_⟩
  rw [← classOf_picardRepresentative U.toScheme.toRingedSpace c]
  exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mpr ⟨e.symm⟩

/-- A nonzero cubic in projective four-space is an ample effective Cartier divisor.
The sheaf attached to its ideal is identified with the actual third Serre twist. -/
theorem isAmple_cubic_divisorSheaf (k : Type u) [Field k] (F : polyGrading k 4 3)
    (hF : (F : MvPolynomial (Fin 5) k) ≠ 0) :
    letI := cubicEquation_cartier k F hF
    Scheme.Modules.IsAmple (AlgebraicGeometry.Proj (polyGrading k 4))
      (Stacks.Divisors.divisorSheaf (cubicIdeal k F)) := by
  let G := polyGrading k 4
  let P := AlgebraicGeometry.Proj G
  let cover := Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 4
  letI (a : ℤ) : Stacks.Ample.IsInvertibleModule P (twistingSheaf G a) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf G cover a
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 4
  letI hJ := cubicEquation_cartier k F hF
  let L : P.Modules := twistingSheaf G 3
  let g := degreeSection G 3 F
  let t := Stacks.PresheafOfModules.sectionOfTop L.val g
  have ht : t.eval (op ⊤) = g := Stacks.PresheafOfModules.sectionOfTop_val_top _ _
  have reg := isRegularSection_of_eval_top_ne_zero (X := P) L t
    (ht.symm ▸ Stacks.ProjectiveSpace.Cohomology.degreeSection_ne_zero k 4 3 F hF)
  have eqD : zeroScheme P L (t.eval (op ⊤)) = cubicIdeal k F :=
    congrArg (zeroScheme P L) ht
  let e : L ≅ Stacks.Divisors.divisorSheaf (cubicIdeal k F) :=
    invertibleSheafIsoZeroSchemeOfIsRegularSection L t reg ≪≫
      eqToIso (congrArg Stacks.Divisors.divisorSheaf eqD)
  obtain ⟨pow⟩ :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.nonempty_tensorPowModule_iso_twistingSheaf
      G cover 3
  letI : Stacks.Ample.IsInvertibleModule P (Stacks.Ample.tensorPowModule P (twistingSheaf G 1) 3) :=
    Stacks.Ample.isInvertibleModule_tensorPowModule P (twistingSheaf G 1) 3
  have hpow := Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple (X := P)
    (twistingSheaf G 1) 3 (by decide) (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 4)
  exact Scheme.Modules.isAmple_of_iso (pow ≪≫ e)
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple P _).2 hpow)

/-- Projective four-space has Serre's S₃, dimension four, and factorial local rings. -/
theorem projectiveFour_serre_dimension_factorial (k : Type u) [Field k] :
    let P := AlgebraicGeometry.Proj (polyGrading k 4)
    letI := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 4
    letI := LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff k 4)
    HasPropertySk P 3 ∧ topologicalKrullDim P = 4 ∧
      ∀ x : P, UniqueFactorizationMonoid (P.presheaf.stalk x) := by
  let P := AlgebraicGeometry.Proj (polyGrading k 4)
  letI := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 4
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff k 4)
  have regular (x : P) : IsRegularLocalRing (P.presheaf.stalk x) :=
    Stacks.AlgebraicGeometry.ProjPolyChart.isRegularLocalRing_stalk_proj k 4 x
  have hCM : IsCohenMacaulay P := by
    apply ((isCohenMacaulay_tfae_stalk P).out 1 2).mpr
    refine ⟨inferInstance, fun x => ?_⟩
    letI := regular x
    exact ⟨inferInstance, IsRegularLocalRing.isCohenMacaulayLocalRing _⟩
  refine ⟨(isCohenMacaulay_iff_forall_hasPropertySk P).mp hCM 3,
    (Stacks.ProjectiveSpace.topologicalKrullDim_proj k (Fin 5)).trans (by norm_num), ?_⟩
  intro x
  letI := regular x
  exact IsRegularLocalRing.uniqueFactorizationMonoid _

end FanoThreefolds
