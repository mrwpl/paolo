import FanoThreefolds.NativeGenusNineConstructionTarget
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf
import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheafPullback
import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
universe u

namespace FanoThreefolds.PanelE.GenusNine

noncomputable def lagrangianToGrassmannian (k : Type u) [Field k] :
    (lagrangianIdeal k).subscheme ⟶ Grassmannian.scheme.{u} 3 6 :=
  IsClosedImmersion.lift (Grassmannian.pluckerMap.{u} 3 6)
    ((lagrangianIdeal k).subschemeι ≫ toOrderedPlucker k)
    ((Grassmannian.pluckerMap.{u} 3 6).ker.le_map_comap (toOrderedPlucker k))

@[reassoc] theorem lagrangianToGrassmannian_plucker (k : Type u) [Field k] :
    lagrangianToGrassmannian k ≫ Grassmannian.pluckerMap.{u} 3 6 =
      (lagrangianIdeal k).subschemeι ≫ toOrderedPlucker k :=
  IsClosedImmersion.lift_fac _ _ _

theorem lagrangian_isPullback (k : Type u) [Field k] :
    IsPullback (lagrangianIdeal k).subschemeι (lagrangianToGrassmannian k)
      (toOrderedPlucker k) (Grassmannian.pluckerMap.{u} 3 6) :=
  isPullback_of_isClosedImmersion _ _ _ _ (lagrangianToGrassmannian_plucker k).symm
    (lagrangianIdeal k).ker_subschemeι.symm

noncomputable def lagrangianToGrassmannianOver (k : Type u) [Field k] :
    (lagrangianIdeal k).subscheme ⟶ Grassmannian.schemeOverRing 3 6 (.of k) :=
  pullback.lift ((lagrangianIdeal k).subschemeι ≫ projToSpecCoeff k 13) (lagrangianToGrassmannian k)
    (Subsingleton.elim _ _)

@[reassoc] theorem lagrangianToGrassmannianOver_base (k : Type u) [Field k] :
    lagrangianToGrassmannianOver k ≫ (Grassmannian.schemeOver.over 3 6 (Spec (.of k))).hom =
      (lagrangianIdeal k).subschemeι ≫ projToSpecCoeff k 13 := pullback.lift_fst _ _ _

@[reassoc] theorem lagrangianToGrassmannianOver_integral (k : Type u) [Field k] :
    lagrangianToGrassmannianOver k ≫ Grassmannian.schemeOver.toIntegral 3 6 (Spec (.of k)) =
      lagrangianToGrassmannian k := pullback.lift_snd _ _ _

variable {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 13))

noncomputable def suppliedToLagrangian (L : Fin 3 → polyGrading k 13 1)
    (hk : j.ker = sectionIdeal k L) : X ⟶ (lagrangianIdeal k).subscheme :=
  IsClosedImmersion.lift (lagrangianIdeal k).subschemeι j (by
    rw [Scheme.IdealSheafData.ker_subschemeι, hk]
    exact le_sup_left)

@[reassoc] theorem suppliedToLagrangian_ι (L : Fin 3 → polyGrading k 13 1)
    (hk : j.ker = sectionIdeal k L) :
    suppliedToLagrangian j L hk ≫ (lagrangianIdeal k).subschemeι = j :=
  IsClosedImmersion.lift_fac _ _ _

instance ambientTwist_invertible (k : Type u) [Field k] (t : ℤ) :
    Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading k 13)) (twistingSheaf (polyGrading k 13) t) :=
  Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
    (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 13) t

instance suppliedTwist_invertible (t : ℤ) : Stacks.Ample.IsInvertibleModule X (sectionTwist j t) :=
  isInvertible_pullbackObj j (twistingSheaf (polyGrading k 13) t)

theorem suppliedHyperplane_ample [IsClosedImmersion j] : Scheme.Modules.IsAmple X (sectionTwist j 1) :=
  isAmple_pullback_of_isFinite j _ ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2
    (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 13))

theorem supplied_proper [IsClosedImmersion j] : IsProper (j ≫ projToSpecCoeff k 13) := by
  letI := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 13
  infer_instance

end FanoThreefolds.PanelE.GenusNine
