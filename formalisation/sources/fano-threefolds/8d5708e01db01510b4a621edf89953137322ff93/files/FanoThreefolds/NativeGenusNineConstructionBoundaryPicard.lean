import FanoThreefolds.NativeGenusNineConstructionBoundaryCharts
import FanoThreefolds.NativeGenusNineConstructionCoordinateInclusion
import FanoThreefolds.PanelBSingleBoundaryPicard
import FanoThreefolds.APIGenusEightConstructionUnit12

open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelE.GenusNine.LinearAmbient
open FanoThreefolds.PanelE.API20261208.GenusEight (twistHom twistHom_apply)
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame (stepSection stepSection_cut pol)
universe u
namespace FanoThreefolds.PanelE.GenusNine.Transversal

variable (k : Type u) [Field k]

theorem ambient_normal : IsNormal (lagrangianIdeal k).subscheme := by
  let G := (lagrangianIdeal k).subscheme
  let U : ULift.{u} (Fin 3 → Bool) → G.affineOpens := fun m =>
    ⟨openChart k m.down, isAffineOpen_subschemeChart _ (chartIndex m.down)⟩
  have criterion : (∃ (I : Type u) (V : I → G.affineOpens),
      IsOpenCover (fun i => (V i : G.Opens)) ∧ ∀ i, IsNormalRing Γ(G,V i)) ↔ IsNormal G :=
    (isNormal_tfae G).out 3 1 rfl rfl
  refine criterion.mp ⟨_, U, IsOpenCover.mk
    ((ULift.down_surjective.iSup_comp (openChart k)).trans (iSup_transversal_eq_top k)), ?_⟩
  intro m
  exact IsNormalRing.congr (cellRing k m.down).symm
    (IsNormalRing.of_isIntegrallyClosed (MvPolynomial (Fin 6) k))

variable [CharZero k]

/-- The actual boundary of the big cell is the divisor of its Plücker section.
Its sheaf generates the integral Picard group of the Lagrangian Grassmannian. -/
theorem ambient_twist_surjective :
    Function.Surjective (twistHom ((lagrangianIdeal k).subschemeι ≫ inclusion k)) := by
  classical
  let G := (lagrangianIdeal k).subscheme
  let j := (lagrangianIdeal k).subschemeι
  let D := bigBoundary k
  let b := j ≫ inclusion k
  let L := pol b 1
  let t := stepSection b (liftForm (bigCoordinate k))
  let big : Fin 3 → Bool := fun _ => false
  let U := openChart k big
  letI : IsIntegral G := ambient_integral k
  letI : IsNormal G := ambient_normal k
  letI : IsLocallyNoetherian (AlgebraicGeometry.Proj (polyGrading k 13)) :=
    Stacks.AlgebraicGeometry.Proj.isLocallyNoetherian_proj _
  letI : IsLocallyNoetherian G := LocallyOfFiniteType.isLocallyNoetherian j
  letI : IsIntegral D.subscheme := boundary_integral k
  letI : Stacks.Ample.IsInvertibleModule G L :=
    FanoThreefolds.PanelE.API20261208.GenusEight.twistInv b 1
  have cut : zeroScheme G L (t.eval (Opposite.op ⊤)) = D :=
    (stepSection_cut b (liftForm (bigCoordinate k))).trans (stepIdeal_eq j (bigCoordinate k))
  have regular : IsRegularSection G.sheaf.obj G.ringCatSheaf.property t := by
    apply isRegularSection_of_eval_top_ne_zero
    intro h
    obtain ⟨x,hx⟩ := common_point k
    have bot : D = ⊥ := cut.symm.trans (by rw [h]; exact zeroScheme_zero G L)
    exact (mem_bigBoundary k x).mp (by change x ∈ D.support; rw [bot, Scheme.IdealSheafData.support_bot]; trivial) (hx big)
  letI : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    cut ▸ (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection _ _ _).2 regular
  have line : L ≅ Stacks.Divisors.divisorSheaf D :=
    invertibleSheafIsoZeroSchemeOfIsRegularSection L t regular ≪≫ eqToIso (congrArg Stacks.Divisors.divisorSheaf cut)
  have one : twistHom b 1 = Stacks.Divisors.picardClass D :=
    (twistHom_apply b 1).trans ((G.picardClass_eq_iff _ _ _ _).2 ⟨line⟩)
  have complement : D.support.compl = U := by
    ext x
    change (x ∉ (bigBoundary k).support) ↔ x ∈ U
    rw [mem_bigBoundary, not_not]
  let e := U.topIso.commRingCatIsoToRingEquiv.trans (cellRing k big)
  have allClasses := FanoThreefolds.PanelB.picard_generated_of_affine_factorial_complement D
    (by rw [complement]; exact isAffineOpen_subschemeChart j (chartIndex big))
    (by rw [complement]; exact e.toMulEquiv.isDomain _)
    (by rw [complement]; exact e.symm.toMulEquiv.uniqueFactorizationMonoid inferInstance)
  intro c
  obtain ⟨n,hn⟩ := allClasses c
  exact ⟨n, by
    calc
      twistHom b n = n • twistHom b 1 := by rw [← map_zsmul]; simp
      _ = c := by rw [one]; exact hn⟩

end FanoThreefolds.PanelE.GenusNine.Transversal
