import FanoThreefolds.NativeGenusTwelveConstructionReferenceBoundaryOverlap
import FanoThreefolds.NativeGenusTenConstructionPicard
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AmpleSmoothIrreducible

open AlgebraicGeometry CategoryTheory Opposite Stacks.ProjectiveChart
open Stacks.SheafOfModules
open FanoThreefolds.PanelG.RegularCut
open FanoThreefolds.PanelE.GenusTen.Adjoint (twistHom twistHom_apply)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u
namespace FanoThreefolds.PanelE.GenusTwelve.Reference
noncomputable section
attribute [local instance] cutBaseInvertible cutTwistInvertible
  FanoThreefolds.recognitionDivisorInvertible MvPolynomial.gradedAlgebra

/-- A coordinate nonzero somewhere defines a regular section on an integral
closed subscheme. This applies both to the first and to the second cut. -/
theorem axis_regular {k : Type u} [Field k] {Z : Scheme.{u}} [IsIntegral Z]
    (j : Z ⟶ Plane k) [IsClosedImmersion j] (v : Column)
    (x : Z) (hx : x ∈ cell j v) :
    IsRegularSection _ _ (cutSection j ⟨1,axis k v⟩) := by
  apply isRegularSection_of_eval_top_ne_zero
  intro h
  have cut : zeroScheme Z (cutTwist j 1) ((cutSection j ⟨1,axis k v⟩).eval (op ⊤)) =
      divisor j (axis k v) := cutIdeal_eq_comap j ⟨1,axis k v⟩
  have bot : divisor j (axis k v) = ⊥ :=
    cut.symm.trans (by rw [h]; exact zeroScheme_zero Z (cutTwist j 1))
  have mem : x ∈ (divisor j (axis k v)).support := by
    rw [bot, Scheme.IdealSheafData.support_bot]
    trivial
  rw [divisor,Scheme.IdealSheafData.support_comap] at mem
  exact (Set.ext_iff.mp (ProjectiveSpectrum.Proj.support_zeroScheme_degreeSection_one
    (polyGrading k orderedDimension)
    (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top _ k) (axis k v)) (j x)).mp mem hx

variable (k : Type u) [Field k] [CharZero k]

theorem p_regular : IsRegularSection _ _ (cutSection (inclusion k) ⟨1,axis k p⟩) := by
  letI := integral k
  obtain ⟨x,hx⟩ := common_point k
  exact axis_regular (inclusion k) p x (hx 0)

theorem r_regular : IsRegularSection _ _ (cutSection (boundaryEmbedding k) ⟨1,axis k r⟩) := by
  letI := boundary_integral k
  obtain ⟨x,hx⟩ := boundary_point k
  exact axis_regular (boundaryEmbedding k) r x (hx 1)

/-- The integral boundary p = 0 generates Picard, since its complement is
affine three-space. The resulting generator is the actual Plücker bundle. -/
theorem twist_surjective [IsAlgClosed k] : Function.Surjective (twistHom (inclusion k)) := by
  let G := member k
  let j := inclusion k
  let D := boundary k
  let U := cell j p
  let H := cutTwist j 1
  let t := cutSection j ⟨1,axis k p⟩
  letI : IsIntegral G := integral k
  letI := smooth_three k
  letI : Smooth (structureMap k) := SmoothOfRelativeDimension.smooth 3 (structureMap k)
  letI : IsNormal G := isNormal_of_smooth_over_field (structureMap k)
  letI : IsLocallyNoetherian (AlgebraicGeometry.Proj (polyGrading k orderedDimension)) :=
    Stacks.AlgebraicGeometry.Proj.isLocallyNoetherian_proj _
  letI : IsLocallyNoetherian G := LocallyOfFiniteType.isLocallyNoetherian j
  letI : IsIntegral D.subscheme := boundary_integral k
  have cut : zeroScheme G H (t.eval (op ⊤)) = D := cutIdeal_eq_comap j ⟨1,axis k p⟩
  have regular : IsRegularSection _ _ t := p_regular k
  letI : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    cut ▸ (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection _ _ _).2 regular
  have iso : H ≅ Stacks.Divisors.divisorSheaf D := invertibleSheafIsoZeroSchemeOfIsRegularSection H t
    regular ≪≫ eqToIso (congrArg Stacks.Divisors.divisorSheaf cut)
  have gen : twistHom j 1 = Stacks.Divisors.picardClass D :=
    (twistHom_apply j 1).trans ((G.picardClass_eq_iff _ _ _ _).2 ⟨iso⟩)
  have compl : D.support.compl = U := by
    ext x
    change (x ∉ (boundary k).support) ↔ x ∈ cell (inclusion k) p
    exact (not_congr (mem_boundary k x)).trans Classical.not_not
  let A := U.topIso.commRingCatIsoToRingEquiv.trans (pRead k)
  have surj := PanelB.picard_generated_of_affine_factorial_complement D
    (by rw [compl]; exact isAffineOpen_subschemeChart j (position p))
    (by rw [compl]; exact A.toMulEquiv.isDomain _)
    (by rw [compl]; exact A.symm.toMulEquiv.uniqueFactorizationMonoid inferInstance)
  intro m
  obtain ⟨n,hn⟩ := surj m
  refine ⟨n,?_⟩
  calc
    twistHom j n = n • twistHom j 1 := by rw [← map_zsmul]; simp
    _ = m := by rw [gen]; exact hn

end
end FanoThreefolds.PanelE.GenusTwelve.Reference
