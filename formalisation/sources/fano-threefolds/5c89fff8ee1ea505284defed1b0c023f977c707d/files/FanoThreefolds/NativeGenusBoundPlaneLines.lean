import FanoThreefolds.NativeGenusBoundLineAdjunction
import FanoThreefolds.NativeGenusBoundPointRestriction
import DelPezzo.BlowupCriterionPlane
import DelPezzo.BlowupCriterionPlanePairing

/-! Actual lines on the exceptional polynomial plane. -/

open AlgebraicGeometry CategoryTheory DelPezzo
open Stacks.Divisors hiding zeroScheme
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)
open FanoThreefolds.PanelB.DegreeBound.HighDegree (pairing_with_cartier_curve)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

variable {k : Type u} [Field k] {X C : Scheme.{u}}

noncomputable abbrev planeTwistModule (k : Type u) [Field k] (m : ℤ) :
    (AlgebraicGeometry.Proj (polyGrading k 2)).Modules := twistingSheaf (polyGrading k 2) m

private theorem equation_class [IsIntegral X] (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L]
    (li : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L)
    (v : Γ(L, ⊤)) (nz : v ≠ 0) :
    letI := isEffectiveCartierDivisor_zeroScheme_of_ne_zero L v nz
    picardClass (zeroScheme X L v) = X.picardClass L li := by
  let D := zeroScheme X L v
  letI : IsEffectiveCartierDivisor D := isEffectiveCartierDivisor_zeroScheme_of_ne_zero L v nz
  let t := Stacks.SheafOfModules.sectionsOfTop L v
  have ev := Stacks.SheafOfModules.sectionsOfTop_eval_top L v
  have reg := isRegularSection_of_eval_top_ne_zero L t (ev.trans_ne nz)
  let e : L ≅ divisorSheaf D := invertibleSheafIsoZeroSchemeOfIsRegularSection L t reg ≪≫
    eqToIso (congrArg Stacks.Divisors.divisorSheaf (congrArg (zeroScheme X L) ev))
  exact (X.picardClass_eq_iff (divisorSheaf D) L
    (isInvertible_invertibleSheaf_picard D) li).2 ⟨e.symm⟩

private theorem move_line_data {p r : C ⟶ Spec (.of k)} [IsProper p] [IsProper r]
    (f : p = r) (d : topologicalKrullDim C = 1) {L M : C.Modules}
    [Stacks.Ample.IsInvertibleModule C L] [Stacks.Ample.IsInvertibleModule C M]
    (e : L ≅ M) (z : genus r = 0) (two : invertibleCurveDegree k r d.le M = 2) :
    genus p = 0 ∧ invertibleCurveDegree k p d.le L = 2 := by
  subst r
  exact ⟨z,(invertibleCurveDegree_eq_of_iso k p d.le e).trans two⟩

theorem plane_linear_rank (q : X ⟶ Spec (.of k))
    (i : AlgebraicGeometry.Proj (polyGrading k 2) ⟶ X) (tr : i ≫ q = projToSpecCoeff k 2) :
    3 ≤ Module.finrank k (globalSectionsOverField k (i ≫ q)
      (twistingSheaf (polyGrading k 2) 1)) := by
  rw [tr]
  have n := (Flag.sections_global (projToSpecCoeff k 2)
    (twistingSheaf (polyGrading k 2) 1) (planeTwistInv k 1)).symm.trans (plane_sections k).2
  exact le_of_eq (by exact_mod_cast n.symm)

variable [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 600000 in
/-- Every nonzero linear equation cuts an integral genus-zero curve.  The
degree-two twist has degree two on the scheme cut out by that equation. -/
theorem plane_line (v : Γ(planeTwistModule k 1, ⊤)) (nz : v ≠ 0) :
    let P := AlgebraicGeometry.Proj (polyGrading k 2)
    let D := zeroScheme P (twistingSheaf (polyGrading k 2) 1) v
    let r := D.subschemeι ≫ projToSpecCoeff k 2
    letI := PanelG.RegularCut.cutTwistInvertible D.subschemeι 2
    IsIntegral D.subscheme ∧ ∃ d : topologicalKrullDim D.subscheme = 1,
      genus r = 0 ∧ invertibleCurveDegree k r d.le
        (PanelG.RegularCut.cutTwist D.subschemeι 2) = 2 := by
  let P := AlgebraicGeometry.Proj (polyGrading k 2)
  let s := projToSpecCoeff k 2
  let T : ℤ → P.Modules := twistingSheaf (polyGrading k 2)
  letI (a : ℤ) : Stacks.Ample.IsInvertibleModule P (T a) :=
    PanelG.RegularCut.cutBaseInvertible k 2 a
  let surf : IsSmoothProjectiveIntegralSurface s := polynomialPlane_isSmoothProjectiveIntegralSurface k
  letI : IsIntegral P := surf.1.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s surf.1.isProjective
  let D := zeroScheme P (T 1) v
  letI : IsEffectiveCartierDivisor D := isEffectiveCartierDivisor_zeroScheme_of_ne_zero (T 1) v nz
  have cl : picardClass D = planeTwistClass k 1 := equation_class (T 1) (planeTwistInv k 1) v nz
  have form (m : ℤ) : CubicPicard.form s surf (planeTwistClass k m) (picardClass D) = m := by
    rw [cl]
    exact (DelPezzo.planeTwistPicardForm k surf.2.2.le m 1).trans (mul_one m)
  have amp : Scheme.Modules.IsAmple P (T 1) :=
    Stacks.PowerFamilyBridge.modulesIsAmple_of_isAmple P (T 1)
      (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 2)
  letI intD : IsIntegral D.subscheme := integral_of_pair_one s surf (T 1) amp D (form 1)
  have d := dimension_of_cartier_prime s surf D
  have cc : CubicPicard.form s surf (picardClass D) (picardClass D) = 1 :=
    (congrArg (fun a => CubicPicard.form s surf a (picardClass D)) cl).trans (form 1)
  have z := genus_of_line s surf (T (-3))
    ⟨DelPezzo.BlowupCriterion.planeCanonicalIsoTwist k⟩ D (form (-3)) cc
  have two := (pairing_with_cartier_curve s surf D d.le (T 2)).symm.trans (form 2)
  exact ⟨intD,d,z,two⟩

/-- The same statement on the actual composite of the line with its plane
immersion, computed with the given polarization on the ambient scheme. -/
theorem exceptional_line (q : X ⟶ Spec (.of k)) [IsProper q]
    (i : AlgebraicGeometry.Proj (polyGrading k 2) ⟶ X) [IsClosedImmersion i]
    (tr : i ≫ q = projToSpecCoeff k 2)
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (pol : (Scheme.Modules.pullback i).obj A ≅ twistingSheaf (polyGrading k 2) 2)
    (v : Γ(planeTwistModule k 1, ⊤)) (nz : v ≠ 0) :
    let P := AlgebraicGeometry.Proj (polyGrading k 2)
    let D := zeroScheme P (twistingSheaf (polyGrading k 2) 1) v
    let b := D.subschemeι ≫ i
    IsIntegral D.subscheme ∧ ∃ d : topologicalKrullDim D.subscheme = 1,
      genus (b ≫ q) = 0 ∧ invertibleCurveDegree k (b ≫ q) d.le
        ((Scheme.Modules.pullback b).obj A) = 2 := by
  let P := AlgebraicGeometry.Proj (polyGrading k 2)
  let D := zeroScheme P (twistingSheaf (polyGrading k 2) 1) v
  obtain ⟨intD,d,z,two⟩ := plane_line v nz
  have eq : (D.subschemeι ≫ i) ≫ q = D.subschemeι ≫ projToSpecCoeff k 2 := by
    rw [Category.assoc,tr]
  letI := PanelG.RegularCut.cutTwistInvertible D.subschemeι 2
  let e : (Scheme.Modules.pullback (D.subschemeι ≫ i)).obj A ≅
      PanelG.RegularCut.cutTwist D.subschemeι 2 :=
    ((Scheme.Modules.pullbackComp D.subschemeι i).app A).symm ≪≫
      (Scheme.Modules.pullback D.subschemeι).mapIso pol
  exact ⟨intD,d,move_line_data eq d e z two⟩

end FanoThreefolds.PanelE.GenusBound.Point
