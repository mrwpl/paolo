import FanoThreefolds.HyperplaneIntersection
import FanoThreefolds.CubicAdjunction
import StacksFrontier.AlgebraicGeometry.ClosedImmersionEuler.Basic
import StacksFrontier.AlgebraicGeometry.CoherentPullback.Basic
import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.TopDegreeVanishing
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.TwistCohomologyMonomial
import StacksFrontier.AlgebraicGeometry.ProperMapping
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.AdditivityUnconditional

open CategoryTheory AlgebraicGeometry TopologicalSpace MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf twistingSheafModule degreeSection
  isCoherent_twistingSheaf_polyGrading)
open Stacks.ProjectiveSpace.Cohomology

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

universe u
namespace FanoThreefolds

@[instance_reducible] noncomputable local instance cubicDegreeModulesMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

variable (k : Type u) [Field k]

private theorem twistCoherent (I : (AlgebraicGeometry.Proj (polyGrading k 4)).IdealSheafData)
    (a : ℤ) : (restrictedTwist I.subschemeι a).IsCoherent := by
  letI : IsLocallyNoetherian (AlgebraicGeometry.Proj (polyGrading k 4)) :=
    LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff k 4)
  letI : IsLocallyNoetherian I.subscheme := isLocallyNoetherian_of_isClosedImmersion I.subschemeι
  exact @isCoherent_pullback _ _ inferInstance I.subschemeι
    (twistingSheafModule (polyGrading k 4) a) (isCoherent_twistingSheaf_polyGrading k 4 a)

private noncomputable abbrev ambientEuler (a : ℤ) : ℤ :=
  @eulerCharacteristic k _ _ (projToSpecCoeff k 4) inferInstance
    (twistingSheafModule (polyGrading k 4) a) (isCoherent_twistingSheaf_polyGrading k 4 a)

private noncomputable abbrev restrictedEuler
    (I : (AlgebraicGeometry.Proj (polyGrading k 4)).IdealSheafData) (a : ℤ) : ℤ :=
  letI := twistCoherent k I a
  eulerCharacteristic k (I.subschemeι ≫ projToSpecCoeff k 4) (restrictedTwist I.subschemeι a)

/-- For twists of degree at least −4, the Euler characteristic on four-space is the
dimension of the degree-a polynomials for nonnegative a and zero otherwise. -/
private theorem ambientEuler_eq (a : ℤ) (ha : -4 ≤ a) :
    ambientEuler k a = if 0 ≤ a then (((5 + a.toNat - 1).choose a.toNat : ℕ) : ℤ) else 0 := by
  let p := projToSpecCoeff k 4
  let L := twistingSheafModule (polyGrading k 4) a
  letI : L.IsCoherent := isCoherent_twistingSheaf_polyGrading k 4 a
  have cmp (q : ℕ) : Module.finrank k (cohomologyOverField k p L q) =
      Module.finrank k (twistCohomology k 4 a q) :=
    (cohomologyOverFieldIsoRestrictScalarsCoeffScalar k 4 L q).toLinearEquiv.finrank_eq
  have vanish (q : ℕ) (hq : q ≠ 0) : Module.finrank k (twistCohomology k 4 a q) = 0 := by
    have hzero : Limits.IsZero (twistCohomology k 4 a q) := by
      by_cases h4 : q = 4
      · subst q
        exact isZero_twistCohomology_top_of_lt k 3 (by omega)
      · exact isZero_twistCohomology k 4 a q (by omega)
    letI := ModuleCat.subsingleton_of_isZero hzero
    exact Module.finrank_zero_of_subsingleton
  change eulerCharacteristic k p L = _
  rw [eulerCharacteristic_eq_finsum]
  simp only [cmp]
  rw [finsum_eq_single _ 0 (fun q hq => by simp [vanish q hq]), pow_zero, one_mul]
  split_ifs with h
  · rw [(twistCohomologyIsoHomogeneous k 4 a h).toLinearEquiv.finrank_eq,
      MvPolynomial.finrank_homogeneousSubmodule, Fintype.card_fin]
  · letI := ModuleCat.subsingleton_of_isZero (isZero_twistCohomology k 4 a 0 (by omega))
    simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero]

/-- The Euler characteristic on the literal zero scheme comes from the exact sequence
of the nonzero cubic section twisted by O(a−3). -/
private theorem restrictedEuler_eq (F : polyGrading k 4 3) (hF : (F : MvPolynomial (Fin 5) k) ≠ 0)
    (a : ℤ) : restrictedEuler k (cubicIdeal k F) a = ambientEuler k a - ambientEuler k (a - 3) := by
  let G := polyGrading k 4
  let P := AlgebraicGeometry.Proj G
  let p := projToSpecCoeff k 4
  let L : P.Modules := twistingSheaf G 3
  let M : P.Modules := twistingSheaf G (a - 3)
  let N : P.Modules := twistingSheaf G a
  let cover := Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 4
  letI (n : ℤ) : Stacks.Ample.IsInvertibleModule P (twistingSheaf G n) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf G cover n
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 4
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  let g := degreeSection G 3 F
  let t := Stacks.PresheafOfModules.sectionOfTop L.val g
  have ht : t.eval (Opposite.op ⊤) = g := Stacks.PresheafOfModules.sectionOfTop_val_top _ _
  have reg := isRegularSection_of_eval_top_ne_zero (X := P) L t
    (ht.symm ▸ degreeSection_ne_zero k 4 3 F hF)
  let J := zeroScheme P L (t.eval (Opposite.op ⊤))
  have hJ : J = cubicIdeal k F := congrArg (zeroScheme P L) ht
  rw [← hJ]
  obtain ⟨h, hse⟩ := shortExact_zeroScheme_twist_of_isRegularSection P L t reg M
  let eN : M ⊗ L ≅ N :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.twistMultiplicationIso G cover (a - 3) 3 ≪≫
      eqToIso (congrArg (twistingSheaf G) (sub_add_cancel a 3))
  letI hcM : M.IsCoherent := isCoherent_twistingSheaf_polyGrading k 4 (a - 3)
  letI hcN : N.IsCoherent := isCoherent_twistingSheaf_polyGrading k 4 a
  letI hcML : (M ⊗ L : P.Modules).IsCoherent :=
    Stacks.AlgebraicGeometry.RelativeSerreVanishing.isCoherent_of_iso eN.symm hcN
  let S := ShortComplex.mk _ _ h
  letI : S.X₃.IsCoherent :=
    Stacks.AlgebraicGeometry.ProperMapping.isCoherent_X₃_of_shortExact_modules hse hcM hcML
  have hadd := eulerCharacteristic_add_of_shortExact k p hse
  let i := J.subschemeι
  letI : IsLocallyNoetherian J.subscheme := isLocallyNoetherian_of_isClosedImmersion i
  let PML := (Scheme.Modules.pullback i).obj (M ⊗ L : P.Modules)
  letI hcPM : PML.IsCoherent := isCoherent_pullback i _
  letI hcPN : ((Scheme.Modules.pullback i).obj N).IsCoherent := twistCoherent k J a
  letI hcPush : ((Scheme.Modules.pushforward i).obj PML).IsCoherent := inferInstanceAs S.X₃.IsCoherent
  have hpush := eulerCharacteristic_pushforward_of_isClosedImmersion k i p PML hcPM hcPush
  have hML := eulerCharacteristic_eq_of_iso k p eN
  have hres := eulerCharacteristic_eq_of_iso k (i ≫ p) ((Scheme.Modules.pullback i).mapIso eN)
  change eulerCharacteristic k p (M ⊗ L) =
    eulerCharacteristic k p M + eulerCharacteristic k p ((Scheme.Modules.pushforward i).obj PML) at hadd
  change eulerCharacteristic k (i ≫ p) ((Scheme.Modules.pullback i).obj N) =
    eulerCharacteristic k p N - eulerCharacteristic k p M
  exact eq_sub_iff_add_eq.mpr (by rw [← hres, ← hpush, add_comm, ← hadd, hML])

/-- The cube of the restricted hyperplane bundle on the given cubic zero scheme is three. -/
theorem cubicEquation_hyperplaneCube (F : polyGrading k 4 3) (hF : (F : MvPolynomial (Fin 5) k) ≠ 0)
    (hd : topologicalKrullDim (cubicIdeal k F).subscheme = 3)
    [IsProper (cubicStructure k F)]
    [Stacks.Ample.IsInvertibleModule _ (restrictedTwist (cubicIdeal k F).subschemeι 1)] :
    selfIntersectionNumber k (cubicStructure k F) (𝟙 _) 3 hd.le
      (restrictedTwist (cubicIdeal k F).subschemeι 1) = 3 := by
  let J := cubicIdeal k F
  let i := J.subschemeι
  let T (a : ℤ) := restrictedTwist i a
  letI (a : ℤ) : (T a).IsCoherent := twistCoherent k J a
  have eqn := selfIntersectionCube_eq_euler (cubicStructure k F) hd.le T (restrictedTwistZero i)
    (fun a => restrictedTwistProduct i a 1 (a + 1) rfl)
  change selfIntersectionNumber k (cubicStructure k F) (𝟙 _) 3 hd.le (T 1) =
    restrictedEuler k J 3 - 3 * restrictedEuler k J 2 + 3 * restrictedEuler k J 1 -
      restrictedEuler k J 0 at eqn
  rw [eqn]
  simp (disch := decide) only [J, restrictedEuler_eq k F hF, ambientEuler_eq]
  decide

end FanoThreefolds
