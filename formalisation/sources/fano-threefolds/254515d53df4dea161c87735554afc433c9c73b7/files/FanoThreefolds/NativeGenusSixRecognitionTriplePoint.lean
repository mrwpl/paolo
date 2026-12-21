import FanoThreefolds.NativeGenusSixRecognitionTarget
import FanoThreefolds.NativeGenusBoundConicMembers
import FanoThreefolds.NativeGenusBoundPointCanonical

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom schemePullbackClass_comp)
open Stacks.ProjectiveFromSections (GeneratesStalks exists_mem_nvCover_of_generatesStalks)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Threefold.Bridges (twistOne)

universe u
namespace FanoThreefolds.PanelE.GenusSixRecognition

open GenusBound GenusBound.Flag GenusBound.Point LowGenus
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance projectiveTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Scheme.{u}} {n : ℕ}

/-- Every hyperplane with multiplicity at least three has negative
intersection against the nef square of the double-point system. -/
theorem triple_point_bound (q : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k q]
    [Smooth q] [IsProper q] (dx : topologicalKrullDim X = 3) (H E : X.picardGroup)
    (cub : ∀ a b c e m r : ℤ,
      picardIntersection k q (𝟙 X) 3 dx.le ![a • H-b • E,c • H-e • E,m • H-r • E] =
        a*c*m*10 - b*e*r)
    (nef : MMP.Mori.IsNef k q (picardRep (H-(2 : ℤ) • E))) :
    ∀ b : ℤ, 3 ≤ b → sections q (H-b • E) = 0 := by
  letI : IsIntegral X := vx.toIsVariety.toIsIntegral
  intro b large
  refine le_antisymm ?_ (Int.natCast_nonneg _)
  by_contra! eff
  have h := nef_square_effective q vx dx _ _ eff nef
  let P := picardIntersection k q (𝟙 X) 3 dx.le
  have product : P ![H-b • E,H-(2 : ℤ) • E,H-(2 : ℤ) • E] = 10 - b*2*2 := by
    have pin (u : ℤ) : H - u • E = (1 : ℤ) • H - u • E :=
      congrArg (· - u • E) (one_smul ℤ H).symm
    refine Eq.trans (congrArg (fun t => P ![t,H-(2 : ℤ) • E,H-(2 : ℤ) • E]) (pin b)) ?_
    refine Eq.trans (congrArg₂ (fun t u => P ![(1 : ℤ) • H-b • E,t,u]) (pin 2) (pin 2)) ?_
    exact (cub 1 b 1 2 1 2).trans (by ring)
  have impossible : 0 ≤ 10 - b*2*2 := h.trans_eq product
  omega

end FanoThreefolds.PanelE.GenusSixRecognition
