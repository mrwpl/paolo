import FanoThreefolds.Cubic
import FanoThreefolds.CubicInvariantsProposal
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.NowhereDenseFibres.Topology
import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.CurveInputs

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Mori (ProperCurve OneCycle NumericalCurveClasses)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds

/-- On a supplied smooth cubic the hyperplane has infinite order in the integral Picard group.
Evaluation against two more copies of the hyperplane sends its class to three. -/
theorem cubicHyperplane_injective {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) [IsClosedImmersion j]
    (F : polyGrading k 4 3) (hF : (F : MvPolynomial (Fin 5) k) ≠ 0)
    (hj : j.ker = cubicIdeal k F) (hs : Smooth (j ≫ projToSpecCoeff k 4))
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf (restrictedTwist j 1)) :
    Function.Injective (zmultiplesHom X.picardGroup (X.picardClass (restrictedTwist j 1) hH)) := by
  classical
  let s := j ≫ projToSpecCoeff k 4
  let H := restrictedTwist j 1
  obtain ⟨_, _, _, hd, hp, invH, _, _, _, _, _, _, cube, _⟩ :=
    cubicThreefoldStatement_proved k X j F hF hj hs
  letI : IsProper s := hp
  letI : Stacks.Ample.IsInvertibleModule X H := invH
  let h := X.picardClass H hH
  let B := picardIntersection k s (𝟙 X) 3 hd.le
  let f := B.toLinearMap (fun _ => h) 0
  have evalH : B (fun _ => h) = 3 :=
    (picardIntersection_picardClass k s (𝟙 X) 3 hd.le (fun _ => H)).trans cube
  have hf : f h = 3 := by
    simpa [f, MultilinearMap.toLinearMap_apply, Function.update_eq_self] using evalH
  intro a b hab
  change a • h = b • h at hab
  have e := congrArg f hab
  have eq : a * 3 = b * 3 := by simpa [map_zsmul, hf, zsmul_eq_mul] using e
  omega

/-- A proper integral threefold contains an integral proper curve. -/
theorem exists_properCurve_of_dim_three {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (s : X ⟶ Spec (.of k)) [IsProper s] (hd : topologicalKrullDim X = 3) :
    Nonempty (ProperCurve s) := by
  classical
  let W : IrreducibleCloseds X := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
  have h : (Order.height W : WithBot ℕ∞) = 3 := calc
    _ = topologicalKrullDim (W : Set X) := (topologicalKrullDim_coe_eq_height W).symm
    _ = topologicalKrullDim X := IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ X).isHomeomorph
    _ = 3 := hd
  have h' : Order.height W = 3 := WithBot.coe_injective h
  obtain ⟨C, _, hC⟩ := (Order.coe_lt_height_iff (x := W) (n := 1)
    (by rw [h']; decide)).mp (by rw [h']; decide)
  let x := C.isIrreducible.genericPoint
  have hx : closure ({x} : Set X) = (C : Set X) :=
    (C.isIrreducible.isGenericPoint_genericPoint C.isClosed).def
  let I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({x} : Set X))
  have eqdim : topologicalKrullDim (MMP.Mori.curveSubschemeAt x) =
      topologicalKrullDim (closure ({x} : Set X)) :=
    IsHomeomorph.topologicalKrullDim_eq _
      ((IsPreimmersion.isEmbedding I.subschemeι).toHomeomorph.trans
        (Homeomorph.setCongr (I.range_subschemeι.trans rfl))).isHomeomorph
  refine ⟨⟨x, MMP.Mori.isProperCurve_of_isProper s ?_⟩⟩
  rw [eqdim, hx, topologicalKrullDim_coe_eq_height, hC]
  rfl

section Numerical

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
variable (H L : X.Modules) [hH : Stacks.Ample.IsInvertibleModule X H]
  [hL : Stacks.Ample.IsInvertibleModule X L]

/-- Degree on a proper integral curve agrees with the integral Picard action. -/
theorem properCurve_degree_of_picardClass_eq_zsmul (C : ProperCurve s) (n : ℤ)
    (h : X.picardClass L hL = n • X.picardClass H hH) :
    C.degree k L = n * C.degree k H := by
  let B := picardIntersection k s C.ι 1 C.dim_le
  have eval (M : X.Modules) [inv : Stacks.Ample.IsInvertibleModule X M] :
      B (fun _ => X.picardClass M inv) = C.degree k M :=
    (picardIntersection_picardClass k s C.ι 1 C.dim_le (fun _ => M)).trans
      (intersectionNumber_one_eq_invertibleCurveDegree k s C.ι C.dim_le M)
  rw [← eval L, ← eval H, h]
  simpa using B.map_smul_univ (fun _ => n) (fun _ => X.picardClass H hH)

/-- The same relation holds on genuine real one-cycles, including arbitrary real coefficients. -/
theorem oneCycle_degree_of_picardClass_eq_zsmul (n : ℤ)
    (h : X.picardClass L hL = n • X.picardClass H hH) (Z : OneCycle ℝ s) :
    OneCycle.degree ℝ s L Z = (n : ℝ) * OneCycle.degree ℝ s H Z := by
  classical
  simp only [OneCycle.degree_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [properCurve_degree_of_picardClass_eq_zsmul s H L C n h, Int.cast_mul]
  ring

/-- If the hyperplane generates Pic, its degree separates numerical one-cycle classes. -/
theorem injective_numericalDegree_of_picardGenerator
    (gen : Function.Surjective (zmultiplesHom X.picardGroup (X.picardClass H hH))) :
    Function.Injective (NumericalCurveClasses.degree s H) := by
  intro a b e
  obtain ⟨Z, rfl⟩ := OneCycle.numericalClass_surjective s a
  obtain ⟨W, rfl⟩ := OneCycle.numericalClass_surjective s b
  change OneCycle.degree ℝ s H Z = OneCycle.degree ℝ s H W at e
  apply OneCycle.numericalClass_eq_iff.mpr
  intro M hM
  obtain ⟨n, hn⟩ := gen (X.picardClass M hM)
  rw [oneCycle_degree_of_picardClass_eq_zsmul s H M n hn.symm Z,
    oneCycle_degree_of_picardClass_eq_zsmul s H M n hn.symm W, e]

/-- An ample invertible sheaf on an actual proper curve gives a nonzero numerical degree test. -/
theorem properCurve_degree_pos_of_ample (C : ProperCurve s) (ample : Scheme.Modules.IsAmple X H) :
    0 < C.degree k H := by
  letI : IsIntegral C.scheme := Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure C.point
  letI hp : IsProper (C.ι ≫ s) := C.isProperCurve.isProper
  letI : LocallyOfFiniteType (C.ι ≫ s) := hp.toLocallyOfFiniteType
  letI : IsVariety k (C.ι ≫ s) := IsVariety.mk
  letI : IsCurve k (C.ι ≫ s) := (isCurve_iff k _).mpr ⟨inferInstance, C.dim_eq⟩
  exact invertibleCurveDegree_pos_of_isAmple_of_isCurve k (C.ι ≫ s) C.dim_le _
    (Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion C.ι H ample)

/-- Picard generation by an ample invertible sheaf implies numerical Picard number one
when the proper scheme contains a proper integral curve. -/
theorem picardNumber_one_of_ample_picardGenerator (C : ProperCurve s)
    (ample : Scheme.Modules.IsAmple X H)
    (gen : Function.Surjective (zmultiplesHom X.picardGroup (X.picardClass H hH))) :
    MMP.Mori.picardNumber s = 1 := by
  let f := NumericalCurveClasses.degree s H
  let z := OneCycle.numericalClass s (C.cycle ℝ)
  have hz : f z = (C.degree k H : ℝ) := OneCycle.degree_cycle ℝ H C
  have hp : 0 < C.degree k H := properCurve_degree_pos_of_ample s H C ample
  have hn : f z ≠ 0 := by rw [hz]; exact_mod_cast hp.ne'
  have onto : Function.Surjective f := by
    intro y
    refine ⟨(y / f z) • z, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ y hn]
  let e := LinearEquiv.ofBijective f ⟨injective_numericalDegree_of_picardGenerator s H gen, onto⟩
  have rank : Module.rank ℝ (NumericalCurveClasses s) = 1 :=
    Module.rank_eq_one_iff_finrank_eq_one.mpr (e.finrank_eq.trans (Module.finrank_self ℝ))
  simp [MMP.Mori.picardNumber, rank]

end Numerical

/-- An explicit comparison from integral hyperplane generation on the cubic to its
conventional numerical Picard number. -/
theorem cubicPicardNumber_of_picardGroup (gen : CubicPicardGroupStatement.{u}) :
    CubicPicardNumberStatement.{u} := by
  intro k _ _ _ X j _ F hF hj hs
  let s := j ≫ projToSpecCoeff k 4
  let G := polyGrading k 4
  let P := AlgebraicGeometry.Proj G
  let O1 := AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf G 1
  obtain ⟨_, _, intX, hd, hp, invH, _⟩ := cubicThreefoldStatement_proved k X j F hF hj hs
  letI : IsIntegral X := intX
  letI : IsProper s := hp
  letI : Stacks.Ample.IsInvertibleModule X (restrictedTwist j 1) := invH
  letI : Stacks.Ample.IsInvertibleModule P O1 :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf G
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 4) 1
  have ample : Scheme.Modules.IsAmple P O1 :=
    (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple P O1).2
      (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 4)
  obtain ⟨C⟩ := exists_properCurve_of_dim_three s hd
  obtain ⟨_, _, surj⟩ := gen k X j F hF hj hs
  exact picardNumber_one_of_ample_picardGenerator s (restrictedTwist j 1) C
    (Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion j O1 ample) surj

end FanoThreefolds
