import FanoThreefolds.NativeGenusTenConstructionBoundary
import FanoThreefolds.PanelGRegularCutEquations
import FanoThreefolds.PanelBSingleBoundaryPicard
import FanoThreefolds.APIGenusEightConstructionUnit12

open AlgebraicGeometry CategoryTheory Opposite Stacks.ProjectiveChart
open Stacks.SheafOfModules
open FanoThreefolds.PanelG.RegularCut
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u
namespace FanoThreefolds.PanelE.GenusTen.Adjoint
noncomputable section
attribute [local instance] cutBaseInvertible cutTwistInvertible
  FanoThreefolds.recognitionDivisorInvertible MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k]

def twistHom {N : ℕ} {X : Scheme.{u}} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) :
    ℤ →+ X.picardGroup := (pullbackPicardHom j).comp (Stacks.PicardUFD.twistPicardHom k N)

theorem twistHom_apply {N : ℕ} {X : Scheme.{u}} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) (n : ℤ) :
    twistHom j n = X.picardClass (cutTwist j n)
      ((isInvertible_iff_algebraicGeometry _ _ _).2 (cutTwistInvertible j n)) :=
  pullbackPicardHom_picardClass j _ (Stacks.PicardUFD.isInvertible_twistingSheaf k N n)

variable (k)

theorem ambient_normal : IsNormal (ambient k) := by
  let G := ambient k
  let U : ULift.{u} (Fin 6) → G.affineOpens := fun j =>
    ⟨subschemeChart (embedding k) (pivotIndex j.down),isAffineOpen_subschemeChart _ _⟩
  have t : (∃ (I : Type u) (V : I → G.affineOpens),
      TopologicalSpace.IsOpenCover (fun j => (V j : G.Opens)) ∧ ∀ j, IsNormalRing Γ(G,V j)) ↔ IsNormal G :=
    (isNormal_tfae G).out 3 1 rfl rfl
  apply t.mp
  refine ⟨_,U,TopologicalSpace.IsOpenCover.mk ?_,fun j => ?_⟩
  · have ker : adjointIdeal k ≤ (embedding k).ker :=
      (Scheme.IdealSheafData.ker_subschemeι (adjointIdeal k)).symm.le
    exact (ULift.down_surjective.iSup_comp (fun i : Fin 6 =>
      subschemeChart (embedding k) (pivotIndex i))).trans (pivot_cover (embedding k) ker)
  · exact IsNormalRing.congr (chartRingEquiv k j.down).symm
      (IsNormalRing.of_isIntegrallyClosed (MvPolynomial (Fin 5) k))

/-- The complement of the factorial chart x₀ ≠ 0 is a single integral Cartier
divisor. Its class is the actual hyperplane class on the split adjoint variety. -/
theorem ambient_twist_surjective [CharZero k] : Function.Surjective (twistHom (embedding k)) := by
  let G := ambient k
  let j := embedding k
  let D := boundary k
  let U := subschemeChart j (0 : Fin 14)
  let H := cutTwist j 1
  let t := cutSection j ⟨1,scalarForm k⟩
  letI : IsIntegral G := ambient_integral k
  letI : IsNormal G := ambient_normal k
  letI : IsLocallyNoetherian (AlgebraicGeometry.Proj (polyGrading k 13)) :=
    Stacks.AlgebraicGeometry.Proj.isLocallyNoetherian_proj _
  letI : IsLocallyNoetherian G := LocallyOfFiniteType.isLocallyNoetherian j
  letI : IsIntegral D.subscheme := boundary_integral k
  have cut : zeroScheme G H (t.eval (op ⊤)) = D := cutIdeal_eq_comap j ⟨1,scalarForm k⟩
  have regular : IsRegularSection _ _ t := by
    apply isRegularSection_of_eval_top_ne_zero
    intro h
    obtain ⟨p,hp⟩ := common_point k
    have bot : D = ⊥ := cut.symm.trans (by rw [h]; exact zeroScheme_zero G H)
    exact (mem_boundary k p).mp (by change p ∈ D.support; rw [bot, Scheme.IdealSheafData.support_bot]; trivial) (hp 0)
  letI : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    cut ▸ (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection _ _ _).2 regular
  have iso : H ≅ Stacks.Divisors.divisorSheaf D := invertibleSheafIsoZeroSchemeOfIsRegularSection H t
    regular ≪≫ eqToIso (congrArg Stacks.Divisors.divisorSheaf cut)
  have gen : twistHom j 1 = Stacks.Divisors.picardClass D :=
    (twistHom_apply j 1).trans ((G.picardClass_eq_iff _ _ _ _).2 ⟨iso⟩)
  have compl : D.support.compl = U := by
    ext p
    change (p ∉ (boundary k).support) ↔ p ∈ subschemeChart (embedding k) (0 : Fin 14)
    exact (not_congr (mem_boundary k p)).trans Classical.not_not
  let A := U.topIso.commRingCatIsoToRingEquiv.trans (chartRingEquiv k 0)
  have surj := PanelB.picard_generated_of_affine_factorial_complement D
    (by rw [compl]; exact isAffineOpen_subschemeChart j (0 : Fin 14))
    (by rw [compl]; exact A.toMulEquiv.isDomain _)
    (by rw [compl]; exact A.symm.toMulEquiv.uniqueFactorizationMonoid inferInstance)
  intro m
  obtain ⟨n,hn⟩ := surj m
  refine ⟨n,?_⟩
  calc
    twistHom j n = n • twistHom j 1 := by rw [← map_zsmul]; simp
    _ = m := by rw [gen]; exact hn

end
end FanoThreefolds.PanelE.GenusTen.Adjoint
