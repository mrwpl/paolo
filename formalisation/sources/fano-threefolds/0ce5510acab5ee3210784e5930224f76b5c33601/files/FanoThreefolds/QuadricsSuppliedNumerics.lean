import FanoThreefolds.QuadricsSuppliedAdjunction
import FanoThreefolds.QuadricsNumerics
import FanoThreefolds.TensorSquareCube

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds

@[instance_reducible] noncomputable local instance quadricsSuppliedNumericsMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- The given embedding has an ample restricted hyperplane, and its square is
the actual ample anticanonical sheaf. Both numerical cubes use the intersection
pairing on the original source. -/
theorem quadrics_supplied_polarization_cubes {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) [IsClosedImmersion j]
    (F G : polyGrading k 5 2) (reg : IsRegularQuadricPair F G)
    (ideal : j.ker = quadricIdeal k F ⊔ quadricIdeal k G) (smooth : Smooth (j ≫ projToSpecCoeff k 5)) :
    let s := j ≫ projToSpecCoeff k 5
    let H := quadricsTwist j 1
    let w := canonicalBundle s
    let A := sheafDual w
    ∃ (hd : topologicalKrullDim X = 3) (_hp : IsProper s)
      (_hH : Stacks.Ample.IsInvertibleModule X H) (_hw : Stacks.Ample.IsInvertibleModule X w)
      (_hA : Stacks.Ample.IsInvertibleModule X A),
      Nonempty (w ≅ quadricsTwist j (-2)) ∧ Nonempty (A ≅ H ⊗ H) ∧
      Scheme.Modules.IsAmple X H ∧ Scheme.Modules.IsAmple X A ∧
      selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 4 ∧ selfIntersectionNumber k s (𝟙 X) 3 hd.le A = 32 := by
  intro s H w A
  let p := projToSpecCoeff k 5
  let P := AlgebraicGeometry.Proj (polyGrading k 5)
  let T : ℤ → P.Modules := twistingSheaf (polyGrading k 5)
  letI : Smooth s := smooth
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 5
  letI : IsProper s := inferInstanceAs (IsProper (j ≫ p))
  obtain ⟨var, _, hd⟩ := quadrics_supplied_geometry j F G reg ideal smooth
  letI : IsProjectiveVariety k s := var
  letI : MMP.Mori.IsVariety k s := var.toIsVariety
  letI : SmoothOfRelativeDimension 3 s :=
    MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 hd
  letI : Stacks.Ample.IsInvertibleModule P (T 1) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
      (polyGrading k 5) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 5) 1
  letI : Stacks.Ample.IsInvertibleModule X H := isInvertible_pullbackObj j (T 1)
  letI hw : Stacks.Ample.IsInvertibleModule X w := Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 w :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 hw
  letI : Stacks.Ample.IsInvertibleModule X A :=
    (Stacks.SheafOfModules.Invertible.isInvertible_dualSheaf X.presheaf X.ringCatSheaf.2 w).toAlgebraicGeometry
  obtain ⟨can⟩ := quadrics_supplied_canonicalTwist j F G reg ideal smooth
  let HH : X.Modules := H ⊗ H
  let inv : w ⊗ (H ⊗ H) ≅ 𝟙_ X.Modules :=
    whiskerRightIso can (H ⊗ H) ≪≫ whiskerLeftIso _ (quadricsTwistProduct j 1 1 2 (by decide)) ≪≫
    quadricsTwistProduct j (-2) 2 0 (by decide) ≪≫ quadricsTwistZero j
  let square : A ≅ H ⊗ H :=
    (Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf X.presheaf X.ringCatSheaf.2 w HH inv).symm
  have hHample : Scheme.Modules.IsAmple X H :=
    Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion j (T 1)
      ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple P (T 1)).2
        (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 5))
  let pow := Stacks.Ample.tensorPowModule X H
  letI : Stacks.Ample.IsInvertibleModule X (pow 2) := Stacks.Ample.isInvertibleModule_tensorPowModule X H 2
  let a : pow 2 ≅ A := (Stacks.Ample.tensorPowModuleAddIso X H 1 1).symm ≪≫
    whiskerRightIso (Stacks.Ample.tensorPowModuleOneIso X H) (pow 1) ≪≫
    whiskerLeftIso H (Stacks.Ample.tensorPowModuleOneIso X H) ≪≫ square.symm
  have hamp : Scheme.Modules.IsAmple X A :=
    Scheme.Modules.isAmple_of_iso a ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X (pow 2)).2
      (Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H 2 (by decide)
        ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).1 hHample)))
  have sections : Module.finrank k (globalSectionsOverField k s H) = 6 :=
    (quadrics_supplied_section_ranks j F G reg ideal).2
  have count := indexTwoSectionCount s hd H hHample ⟨square⟩
  have cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 4 := by
    rw [sections] at count
    omega
  refine ⟨hd, inferInstance, inferInstance, hw, inferInstance, ⟨can⟩, ⟨square⟩, hHample, hamp, cube, ?_⟩
  rw [cube_of_tensorSquare s hd.le H A square, cube]
  decide

end FanoThreefolds
