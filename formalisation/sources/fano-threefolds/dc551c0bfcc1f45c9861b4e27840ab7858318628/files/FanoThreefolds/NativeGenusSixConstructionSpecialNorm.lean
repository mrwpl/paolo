import FanoThreefolds.NativeGenusSixConstructionSpecialBranchIso
import FanoThreefolds.NativeGenusSixConstructionSpecialRamification
import FanoThreefolds.PanelEDoubleQuadricRamification
import FanoThreefolds.PanelERamificationPicard

open AlgebraicGeometry CategoryTheory Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.SheafOfModules (pullbackPicardHom pullbackPicardHom_picardClass pullbackPicardHom_comp_apply)

universe u

namespace FanoThreefolds.PanelE.GenusSix.DirectionChart

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {ι : Type*}
    (G : ι → polyGrading k 6 2) (F : polyGrading k 7 2) (hc : Square.vertexScalar F ≠ 0)

/-- Restricting twice a Picard class to the actual ramification thickening and
applying the finite-flat norm shows that it comes from the direction variety. -/
theorem special_twice_is_pullback (s : (closedQuadrics (fullForms G F)).subscheme ⟶ Spec (.of k))
    [proj : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim (closedQuadrics (fullForms G F)).subscheme = 3) :
    ∀ c : (closedQuadrics (fullForms G F)).subscheme.picardGroup,
      ∃ y : (closedQuadrics G).subscheme.picardGroup, (2 : ℤ) • c = pullbackPicardHom (specialProjection G F hc) y := by
  let π := specialProjection G F hc
  let D := branchIdeal G F
  let R := ramificationIdeal G F
  let M := D.comap π
  letI : IsProper s := isProper_of_isProjectiveMorphism s proj.isProjective
  letI : IsIntegral (closedQuadrics (fullForms G F)).subscheme := proj.toIsVariety.toIsIntegral
  letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2 := specialProjection_rank_two G F hc
  letI : IsFinite π := Stacks.Morphisms.isFinite_of_isFiniteLocallyFreeOfRank π 2
  obtain ⟨cart, _, ample, nonempty⟩ := special_ramification_cartier G F hc s dim
  letI : Stacks.Divisors.IsEffectiveCartierDivisor R := cart
  have square : M = R^2 := special_ramification_square G F hc
  have inclusion : M ≤ R := by
    rw [square]
    simpa only [pow_one] using
      (Stacks.Thickenings.idealSheaf_pow_le_pow_right (I := R) (by decide : 1 ≤ 2))
  let z := Scheme.IdealSheafData.inclusion inclusion
  let f := Scheme.IdealSheafData.subschemeMap M D π (D.le_map_comap π)
  letI : IsIso (z ≫ f) := special_branch_thickening_iso G F hc inclusion
  have small (T : (closedQuadrics (fullForms G F)).subscheme.IdealSheafData) (eq : T = R^2) (h : T ≤ R) :
      Function.Injective (pullbackPicardHom (Scheme.IdealSheafData.inclusion h)) := by
    subst T
    exact RamificationPicard.injective_ramificationFirstThickening s dim R ample h
  have restrict : Function.Injective (pullbackPicardHom (z ≫ M.subschemeι)) := by
    rw [show z ≫ M.subschemeι = R.subschemeι from Scheme.IdealSheafData.inclusion_subschemeι inclusion]
    exact RamificationPicard.injective_ramificationRestriction s dim R ample nonempty
  intro c
  exact ⟨quadricNorm π c, twice_eq_pull_norm_of_ramification π M.subschemeι f D.subschemeι z
    (Stacks.Bertini.isPullback_subschemeι_comap D π) (small M square inclusion) restrict c⟩

/-- Integral Picard pullback along the comparison of the supplied scheme and
the quadratic sheet preserves the actual chosen hyperplane class. -/
theorem twice_to_supplied {X Z Y : Scheme.{u}} (a : X ≅ Z) (π : Z ⟶ Y)
    (B : Y.Modules) (hB : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf B)
    (genB : Function.Surjective (zmultiplesHom Y.picardGroup (Y.picardClass B hB)))
    (H : X.Modules) (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
    (pol : (Scheme.Modules.pullback (a.hom ≫ π)).obj B ≅ H)
    (twice : ∀ c : Z.picardGroup, ∃ y : Y.picardGroup, (2 : ℤ) • c = pullbackPicardHom π y) :
    ∀ x : X.picardGroup, ∃ n : ℤ, (2 : ℤ) • x = n • X.picardClass H hH := by
  have line : pullbackPicardHom (a.hom ≫ π) (Y.picardClass B hB) = X.picardClass H hH :=
    (pullbackPicardHom_picardClass (a.hom ≫ π) B hB).trans ((X.picardClass_eq_iff _ _ _ _).2 ⟨pol⟩)
  intro x
  let e := Stacks.SheafOfModules.picardGroupAddEquivOfIso a
  have back : pullbackPicardHom a.hom (e x) = x := e.symm_apply_apply x
  obtain ⟨y, eq⟩ := twice (e x)
  obtain ⟨n, hy⟩ := genB y
  change n • Y.picardClass B hB = y at hy
  refine ⟨n, ?_⟩
  calc
    _ = pullbackPicardHom a.hom ((2 : ℤ) • e x) := by rw [map_zsmul, back]
    _ = pullbackPicardHom a.hom (pullbackPicardHom π y) := congrArg (pullbackPicardHom a.hom) eq
    _ = pullbackPicardHom (a.hom ≫ π) y := (pullbackPicardHom_comp_apply a.hom π y).symm
    _ = _ := by rw [← hy, map_zsmul, line]

end FanoThreefolds.PanelE.GenusSix.DirectionChart
