import FanoThreefolds.QuadricsConstructionSecondCut
import FanoThreefolds.RecognitionSectionsMember
import StacksFrontier.AlgebraicGeometry.Modules.SectionsLeftExact
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.HypersurfaceTwistCohomology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection twistTensorIsoTwist)
open Stacks.ProjectiveSpace.Cohomology
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance quadricsSectionsMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- On any first quadric the twists have no intermediate cohomology in degrees
one through three, and negative twists also have no degree-zero cohomology. -/
theorem quadrics_first_twist_vanishes {k : Type u} [Field k] (F : polyGrading k 5 2)
    (hF : F.val ≠ 0) (n : ℤ) (q : ℕ) (hq : (q = 0 ∧ n < 0) ∨ (0 < q ∧ q ≤ 3)) :
    IsZero (cohomologyOverField k ((quadricIdeal k F).subschemeι ≫ projToSpecCoeff k 5)
      (quadricsTwist (quadricIdeal k F).subschemeι n) q) := by
  let P := AlgebraicGeometry.Proj (polyGrading k 5)
  let T : ℤ → P.Modules := twistingSheaf (polyGrading k 5)
  letI (a : ℤ) : Stacks.Ample.IsInvertibleModule P (T a) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
      (polyGrading k 5) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 5) a
  let t := Stacks.Divisors.sectionsOfTop (X := P) (T 2) (degreeSection (polyGrading k 5) 2 F)
  have ev : t.eval (op ⊤) = degreeSection (polyGrading k 5) 2 F :=
    Stacks.Divisors.sectionsOfTop_eval_top (X := P) _ _
  have hz := isZero_rightDerived_pullback_twistingSheaf k 5 q 2 n t
    (ev.trans_ne (degreeSection_ne_zero k 5 2 F hF))
    (isZero_twistCohomology k 5 n q (by omega))
    (isZero_twistCohomology k 5 (n-2) (q+1) (by omega))
  have hD : zeroScheme P (T 2) (t.eval (op ⊤)) = quadricIdeal k F := congrArg _ ev
  apply (congrArg (fun D : P.IdealSheafData => IsZero (cohomologyOverField k
    (D.subschemeι ≫ projToSpecCoeff k 5) ((Scheme.Modules.pullback D.subschemeι).obj (T n)) q)) hD).mp
  let i := (zeroScheme P (T 2) (t.eval (op ⊤))).subschemeι
  let s := i ≫ projToSpecCoeff k 5
  exact (ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ ⊤ (by simp)).hom).map_isZero hz

/-- The actual restriction map in a regular Cartier cut is bijective if both
of the first two cohomology groups of the kernel twist vanish. -/
theorem quadrics_regularCut_restriction {k : Type u} [Field k] {Y : Scheme.{u}}
    (s : Y ⟶ Spec (.of k)) (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    (t : L.sections) (reg : IsRegularSection Y.sheaf.obj Y.ringCatSheaf.2 t)
    (M : Y.Modules) [Stacks.Ample.IsInvertibleModule Y M]
    (h₀ : IsZero (cohomologyOverField k s M 0)) (h₁ : IsZero (cohomologyOverField k s M 1)) :
    Function.Bijective (pullbackGlobalSections (zeroScheme Y L (t.eval (op ⊤))).subschemeι (M ⊗ L)) := by
  let i := (zeroScheme Y L (t.eval (op ⊤))).subschemeι
  let f : M ⟶ M ⊗ L := (ρ_ M).inv ≫ M ◁ L.unitHomEquiv.symm t
  let g := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (M ⊗ L)
  obtain ⟨w, seq⟩ := shortExact_zeroScheme_twist_of_isRegularSection Y L t reg M
  have seq' : (ShortComplex.mk f g w).ShortExact := seq
  letI : Mono f := seq'.mono_f
  letI : Subsingleton (cohomologyOverField k s M 0) := ModuleCat.subsingleton_of_isZero h₀
  letI : Subsingleton (cohomologyOverField k s M 1) := ModuleCat.subsingleton_of_isZero h₁
  rw [pullbackGlobalSections_eq_unit]
  change Function.Bijective (g.app ⊤)
  constructor
  · intro x y eq
    apply sub_eq_zero.mp
    have hxy : g.app ⊤ (x-y) = 0 := by rw [map_sub, eq, sub_self]
    obtain ⟨a,ha⟩ := Stacks.AlgebraicGeometry.Modules.exists_app_eq_of_exact f g w seq'.exact ⊤ (x-y) hxy
    have az : a = 0 := (cohomologyOverFieldZeroEquivSections k s M).symm.injective (Subsingleton.elim _ _)
    simpa only [az, map_zero] using ha.symm
  · obtain ⟨δ, _, _, hδ, _⟩ := exists_cohomologyOverField_longExactSequence k s seq'
    apply (surjective_cohomologyOverFieldMap_zero_iff k s g).mp
    exact fun y => (hδ 0 y).mp (Subsingleton.elim _ _)

private theorem quadrics_restriction_congr {Y Z : Scheme.{u}} (j : Z ⟶ Y) {A B : Y.Modules}
    (e : A ≅ B) (h : Function.Bijective (pullbackGlobalSections j A)) :
    Function.Bijective (pullbackGlobalSections j B) := by
  let p := (Scheme.Modules.pullback j).mapIso e
  have up : Function.Bijective (e.hom.app ⊤) :=
    ⟨Function.LeftInverse.injective (Scheme.Modules.app_inv_app e ⊤),
     Function.RightInverse.surjective (Scheme.Modules.app_inv_app e.symm ⊤)⟩
  have down : Function.Bijective (p.hom.app ⊤) :=
    ⟨Function.LeftInverse.injective (Scheme.Modules.app_inv_app p ⊤),
     Function.RightInverse.surjective (Scheme.Modules.app_inv_app p.symm ⊤)⟩
  constructor
  · intro x y eq
    obtain ⟨a,rfl⟩ := up.2 x
    obtain ⟨b,rfl⟩ := up.2 y
    rw [pullbackGlobalSections_natural j e.hom a, pullbackGlobalSections_natural j e.hom b] at eq
    exact congrArg (e.hom.app ⊤) (h.1 (down.1 eq))
  · intro y
    obtain ⟨z,rfl⟩ := down.2 y
    obtain ⟨x,rfl⟩ := h.2 z
    exact ⟨e.hom.app ⊤ x, pullbackGlobalSections_natural j e.hom x⟩

/-- Restriction from the first quadric to the second cut is bijective on the
actual global sections for all twists of degree at most one. -/
theorem quadrics_second_sections {k : Type u} [Field k] (F G : polyGrading k 5 2)
    (reg : IsRegularQuadricPair F G) (n : ℤ) (hn : n ≤ 1) :
    let Q := quadricIdeal k F
    let i := Q.subschemeι
    Function.Bijective (pullbackGlobalSections ((quadricIdeal k G).comap i).subschemeι (quadricsTwist i n)) := by
  intro Q i
  let p := projToSpecCoeff k 5
  let T : ℤ → (AlgebraicGeometry.Proj (polyGrading k 5)).Modules := twistingSheaf (polyGrading k 5)
  letI (a : ℤ) : Stacks.Ample.IsInvertibleModule _ (T a) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
      (polyGrading k 5) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 5) a
  let V := quadricsTwist i
  letI (a : ℤ) : Stacks.Ample.IsInvertibleModule Q.subscheme (V a) := isInvertible_pullbackObj i (T a)
  let t := quadricsSecondSection F G
  let C := zeroScheme Q.subscheme (V 2) (t.eval (op ⊤))
  have hF := (quadrics_pair_cancel F G reg).1
  have bij := quadrics_regularCut_restriction (i ≫ p) (V 2) t (quadrics_second_regular F G reg)
    (V (n-2)) (quadrics_first_twist_vanishes F hF _ 0 (by omega))
    (quadrics_first_twist_vanishes F hF _ 1 (by omega))
  have e : (V (n-2) ⊗ V 2 : Q.subscheme.Modules) ≅ V n :=
    (Stacks.Tag01VSPullbackTensor.schemePullbackTensorIso i (T (n-2)) (T 2)).symm ≪≫
      (Scheme.Modules.pullback i).mapIso (twistTensorIsoTwist (polyGrading k 5)
        (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 6) k) (n-2) 2 n (by omega))
  have ev : t.eval (op ⊤) = pullbackGlobalSections i (T 2) (degreeSection (polyGrading k 5) 2 G) :=
    Stacks.SheafOfModules.sectionsOfTop_eval_top _ _
  have eqC : C = (quadricIdeal k G).comap i :=
    (congrArg (zeroScheme Q.subscheme (V 2)) ev).trans
      (Stacks.Divisors.zeroScheme_pullback i (T 2) (degreeSection (polyGrading k 5) 2 G))
  exact (congrArg (fun D : Q.subscheme.IdealSheafData =>
    Function.Bijective (pullbackGlobalSections D.subschemeι (V n))) eqC).mp
      (quadrics_restriction_congr C.subschemeι e bij)

/-- The ambient restriction to one nonzero quadric is bijective on sections
in degrees at most one, including for a singular or nonreduced quadric. -/
theorem quadrics_first_sections {k : Type u} [Field k] (F : polyGrading k 5 2)
    (hF : F.val ≠ 0) (n : ℤ) (hn : n ≤ 1) :
    Function.Bijective (pullbackGlobalSections (quadricIdeal k F).subschemeι
      (twistingSheaf (polyGrading k 5) n)) := by
  let P := AlgebraicGeometry.Proj (polyGrading k 5)
  let p := projToSpecCoeff k 5
  let T : ℤ → P.Modules := twistingSheaf (polyGrading k 5)
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 5
  letI (a : ℤ) : Stacks.Ample.IsInvertibleModule P (T a) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
      (polyGrading k 5) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 5) a
  let t := Stacks.Divisors.sectionsOfTop (X := P) (T 2) (degreeSection (polyGrading k 5) 2 F)
  have ev : t.eval (op ⊤) = degreeSection (polyGrading k 5) 2 F :=
    Stacks.Divisors.sectionsOfTop_eval_top (X := P) _ _
  have reg := isRegularSection_of_eval_top_ne_zero (X := P) (T 2) t
    (ev.trans_ne (degreeSection_ne_zero k 5 2 F hF))
  have vanish (q : ℕ) (hq : q ≤ 1) : IsZero (cohomologyOverField k p (T (n-2)) q) := by
    have hz := isZero_rightDerived_sections_twistingSheaf k 5 q (n-2)
      (isZero_twistCohomology k 5 (n-2) q (by omega))
    exact (ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE ⊤ ⊤ (by simp)).hom).map_isZero hz
  let C := zeroScheme P (T 2) (t.eval (op ⊤))
  have eqC : C = quadricIdeal k F := congrArg (zeroScheme P (T 2)) ev
  have bij := quadrics_regularCut_restriction p (T 2) t reg (T (n-2))
    (vanish 0 (by decide)) (vanish 1 (by decide))
  have e := twistTensorIsoTwist (polyGrading k 5)
    (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 6) k) (n-2) 2 n (by omega)
  exact (congrArg (fun D : P.IdealSheafData =>
    Function.Bijective (pullbackGlobalSections D.subschemeι (T n))) eqC).mp
      (quadrics_restriction_congr C.subschemeι e bij)

end FanoThreefolds
