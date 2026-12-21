import FanoThreefolds.RecognitionGeometryEquation
import FanoThreefolds.CubicDegree
import FanoThreefolds.CubicTransport
import StacksFrontier.AlgebraicGeometry.Curves.PlaneCurveGenus
import StacksFrontier.AlgebraicGeometry.EulerCharIso.SchemeIsoDegree

open CategoryTheory AlgebraicGeometry TopologicalSpace MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf twistingSheafModule degreeSection
  isCoherent_twistingSheaf_polyGrading)
open Stacks.ProjectiveSpace.Cohomology

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

namespace FanoThreefolds

@[instance_reducible] noncomputable local instance recognitionGeometryEulerMonoidal
    (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

variable (k : Type u) [Field k]

private noncomputable abbrev ambientTwistEuler (n : ℤ) : ℤ :=
  @eulerCharacteristic k _ _ (projToSpecCoeff k 4) inferInstance
    (twistingSheafModule (polyGrading k 4) n) (isCoherent_twistingSheaf_polyGrading k 4 n)

/-- On four-space, the top cohomology of the twist `−2−d` has one basis vector for
each Laurent monomial all five of whose exponents are strictly negative. -/
theorem fourSpace_inverseTwist_top_finrank (d : ℕ) :
    Module.finrank k (twistCohomology k 4 (-((d + 2 : ℕ) : ℤ)) 4) = (d + 1).choose 4 := by
  rw [(twistCohomologyIsoNegative k 4 _ (by omega)).toLinearEquiv.finrank_eq,
    Module.finrank_eq_nat_card_basis (negativeTwistPartBasis k 4 _)]
  by_cases hd : 5 ≤ d + 2
  · rw [Nat.card_eq_of_bijective _ (negativeLaurentMonomialsEquivMonomials 4 (d + 2) hd).bijective,
      MvPolynomial.nat_card_degree_eq, Fintype.card_fin]
    rw [show 4 + 1 + (d + 2 - (4 + 1)) - 1 = d + 1 by omega,
      show d + 2 - (4 + 1) = (d + 1) - 4 by omega, Nat.choose_symm (by omega)]
  · have he := (negativeLaurentMonomials_eq_empty_iff 4 (-((d + 2 : ℕ) : ℤ))).2 (by omega)
    rw [he, Nat.choose_eq_zero_of_lt (by omega : d + 1 < 4)]
    simp

/-- The sign in this negative-twist Euler characteristic is positive because
projective four-space has even dimension. -/
theorem fourSpace_inverseTwist_euler (d : ℕ) :
    ambientTwistEuler k (-((d + 2 : ℕ) : ℤ)) = ((d + 1).choose 4 : ℕ) := by
  let a : ℤ := -((d + 2 : ℕ) : ℤ)
  let p := projToSpecCoeff k 4
  let L := twistingSheafModule (polyGrading k 4) a
  letI : L.IsCoherent := isCoherent_twistingSheaf_polyGrading k 4 a
  have cmp (q : ℕ) : Module.finrank k (cohomologyOverField k p L q) =
      Module.finrank k (twistCohomology k 4 a q) :=
    (cohomologyOverFieldIsoRestrictScalarsCoeffScalar k 4 L q).toLinearEquiv.finrank_eq
  have vanish (q : ℕ) (hq : q ≠ 4) : Module.finrank k (twistCohomology k 4 a q) = 0 := by
    have ha : a < 0 := by dsimp [a]; omega
    letI := ModuleCat.subsingleton_of_isZero (isZero_twistCohomology k 4 a q (by omega))
    exact Module.finrank_zero_of_subsingleton
  change eulerCharacteristic k p L = _
  rw [eulerCharacteristic_eq_finsum]
  simp only [cmp]
  rw [finsum_eq_single _ 4 (fun q hq => by simp [vanish q hq])]
  rw [show Module.finrank k (twistCohomology k 4 a 4) = (d + 1).choose 4 from
    fourSpace_inverseTwist_top_finrank k d]
  ring

variable {k}

theorem embeddedTwist_coherent {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) [IsClosedImmersion j] (n : ℤ) :
    (restrictedTwist j n).IsCoherent := by
  letI : IsLocallyNoetherian (AlgebraicGeometry.Proj (polyGrading k 4)) :=
    LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff k 4)
  letI : IsLocallyNoetherian X := isLocallyNoetherian_of_isClosedImmersion j
  exact @isCoherent_pullback _ _ inferInstance j _
    (isCoherent_twistingSheaf_polyGrading k 4 n)

noncomputable abbrev embeddedTwistEuler {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) [IsClosedImmersion j] (n : ℤ) : ℤ :=
  @eulerCharacteristic k _ X (j ≫ projToSpecCoeff k 4) inferInstance
    (restrictedTwist j n) (embeddedTwist_coherent j n)

/-- The Euler characteristic of a twist on a degree-`d` hypersurface follows from
the exact sequence of its equation, including the scheme structure of its zero locus. -/
theorem equationTwistEuler_sub {d : ℕ} (F : polyGrading k 4 d)
    (hF : (F : MvPolynomial (Fin 5) k) ≠ 0) (a : ℤ) :
    embeddedTwistEuler (fourSpaceEquationIdeal F).subschemeι a =
      ambientTwistEuler k a - ambientTwistEuler k (a - d) := by
  let G := polyGrading k 4
  let P := AlgebraicGeometry.Proj G
  let p := projToSpecCoeff k 4
  let T (n : ℤ) : P.Modules := twistingSheaf G n
  let cov := Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 4
  letI (n : ℤ) : Stacks.Ample.IsInvertibleModule P (T n) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf G cov n
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 4
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  let t := Stacks.PresheafOfModules.sectionOfTop (T d).val (degreeSection G d F)
  have ht : t.eval (Opposite.op ⊤) = degreeSection G d F :=
    Stacks.PresheafOfModules.sectionOfTop_val_top _ _
  have hreg := isRegularSection_of_eval_top_ne_zero (X := P) (T d) t
    (ht.symm ▸ degreeSection_ne_zero k 4 d F hF)
  let J := zeroScheme P (T d) (t.eval (Opposite.op ⊤))
  have hJ : J = fourSpaceEquationIdeal F := congrArg (zeroScheme P (T d)) ht
  rw [← hJ]
  let A := T (a - d)
  let B := T a
  let i := J.subschemeι
  obtain ⟨w, hse⟩ := shortExact_zeroScheme_twist_of_isRegularSection P (T d) t hreg A
  let e : A ⊗ T d ≅ B := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.twistMultiplicationIso
    G cov (a - d) d ≪≫ eqToIso (congrArg T (sub_add_cancel a (d : ℤ)))
  letI hA : A.IsCoherent := isCoherent_twistingSheaf_polyGrading k 4 _
  letI hB : B.IsCoherent := isCoherent_twistingSheaf_polyGrading k 4 _
  letI hAB : (A ⊗ T d : P.Modules).IsCoherent :=
    Stacks.AlgebraicGeometry.RelativeSerreVanishing.isCoherent_of_iso e.symm hB
  let S := ShortComplex.mk _ _ w
  letI : S.X₃.IsCoherent :=
    Stacks.AlgebraicGeometry.ProperMapping.isCoherent_X₃_of_shortExact_modules hse hA hAB
  letI : IsLocallyNoetherian J.subscheme := isLocallyNoetherian_of_isClosedImmersion i
  let U := (Scheme.Modules.pullback i).obj (A ⊗ T d : P.Modules)
  letI hU : U.IsCoherent := isCoherent_pullback i _
  letI : ((Scheme.Modules.pullback i).obj B).IsCoherent := embeddedTwist_coherent i a
  letI hPU : ((Scheme.Modules.pushforward i).obj U).IsCoherent := inferInstanceAs S.X₃.IsCoherent
  have hadd := eulerCharacteristic_add_of_shortExact k p hse
  have hamb := eulerCharacteristic_eq_of_iso k p e
  have hres := eulerCharacteristic_eq_of_iso k (i ≫ p) ((Scheme.Modules.pullback i).mapIso e)
  have hpush := eulerCharacteristic_pushforward_of_isClosedImmersion k i p U hU hPU
  change eulerCharacteristic k p (A ⊗ T d) =
    eulerCharacteristic k p A + eulerCharacteristic k p ((Scheme.Modules.pushforward i).obj U) at hadd
  change eulerCharacteristic k (i ≫ p) ((Scheme.Modules.pullback i).obj B) =
    eulerCharacteristic k p B - eulerCharacteristic k p A
  exact eq_sub_iff_add_eq.mpr (by rw [← hres, ← hpush, add_comm, ← hadd, hamb])

/-- For a hypersurface of degree `d`, the inverse-square Euler characteristic is
`-choose(d+1,4)`. -/
theorem equation_inverseSquare_euler {d : ℕ} (F : polyGrading k 4 d)
    (hF : (F : MvPolynomial (Fin 5) k) ≠ 0) :
    embeddedTwistEuler (fourSpaceEquationIdeal F).subschemeι (-2) =
      -((d + 1).choose 4 : ℤ) := by
  rw [equationTwistEuler_sub F hF,
    show (-2 : ℤ) - d = -((d + 2 : ℕ) : ℤ) by push_cast; ring,
    fourSpace_inverseTwist_euler k d]
  have hzero := fourSpace_inverseTwist_euler k 0
  norm_num at hzero
  rw [hzero, show Nat.choose 1 4 = 0 by decide, Nat.cast_zero, zero_sub]

end FanoThreefolds
