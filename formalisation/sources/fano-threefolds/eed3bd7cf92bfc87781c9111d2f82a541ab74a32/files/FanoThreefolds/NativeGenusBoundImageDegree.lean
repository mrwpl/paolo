import FanoThreefolds.NativeGenusBoundProjection
import FanoThreefolds.NativeGenusBoundGeneratedMap
import FanoThreefolds.NativeGenusBoundBirationalCube
import FanoThreefolds.LowGenusImageEquations
import StacksFrontier.AlgebraicGeometry.Chow.FlatPullbackCycles.SchemeTheoreticImage

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point
open LowGenus
open Projection (count count_pos count_succ image_lowRank)

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

variable {k : Type u} [Field k] {X : Scheme.{u}} {N m : ℕ}

def NoTwoProducts (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) : Prop :=
  ∀ Q : polyGrading k N 2, Q.val ≠ 0 → PanelG.RegularCut.equationIdeal Q ≤ j.ker →
    ¬ ∃ l : Fin 4 → polyGrading k N 1,
      Q.val = (l 0).val * (l 1).val + (l 2).val * (l 3).val

variable [IsAlgClosed k] [CharZero k]

/-- If the three-dimensional image has at most minimal degree, the
quadrics in its actual ideal contain a sum of two products. -/
theorem strict_image_degree (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k (m+6)))
    [IsProper j] [IsIntegral j.image] (dy : topologicalKrullDim j.image = 3)
    (lin : Function.Injective (pullbackSectionTop j (twistingSheaf (polyGrading k (m+6)) 1)))
    (excl : NoTwoProducts j) :
    (m : ℤ) + 4 < selfIntersectionNumber k (j.imageι ≫ projToSpecCoeff k (m+6))
      (𝟙 _) 3 dy.le (PanelG.RegularCut.cutTwist j.imageι 1) := by
  by_contra! small
  let i := j.imageι
  let q := i ≫ projToSpecCoeff k (m+6)
  let L := PanelG.RegularCut.cutTwist i 1
  let T := twistingSheaf (polyGrading k (m+6)) 1
  letI : IsClosedImmersion i := IsClosedImmersion.instSubschemeι _
  letI : IsProper q := inferInstanceAs (IsProper (i ≫ projToSpecCoeff k (m+6)))
  letI : Stacks.Ample.IsInvertibleModule _ L := PanelG.RegularCut.cutTwistInvertible i 1
  have degree : selfIntersectionNumber k q (𝟙 _) 3 dy.le L ≤ (m : ℤ) + 4 := small
  have ample := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2
    (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k (m+6))
  have bound := squareSections_le_four_cube_add_six q dy i rfl L
    (Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion i _ ample) (Iso.refl _)
  have formRank : Module.finrank k (polyGrading k (m+6) 2) =
      count (m+1) + 4 * (m+4) + 6 := by
    change Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin (m+7)) k 2) = _
    rw [MvPolynomial.finrank_homogeneousSubmodule,Fintype.card_fin]
    change count (m+5) = _
    rw [count_succ (m+4),count_succ (m+3),count_succ (m+2),count_succ (m+1)]
    omega
  let e := PanelB.polynomialPullbackTwistPower i L (Iso.refl _) 2
  have rank := (finrank_globalSectionsOverField k q _).trans
    ((finrank_cohomologyOverField_eq_of_iso k q e 0).trans (finrank_globalSectionsOverField k q _).symm)
  obtain ⟨F,ind,eqs⟩ := existsIndependentEquations i 2 (count (m+1)) (count_pos _) (by
    change count (m+1) + Module.finrank k (globalSectionsOverField k q
      (PanelG.RegularCut.cutTwist i (2 : ℤ))) ≤ _
    rw [formRank,rank]
    omega)
  have full : Function.Injective (pullbackSectionTop (j.toImage ≫ i) T) := by
    rw [show j.toImage ≫ i = j from j.toImage_imageι]
    exact lin
  have nd : Function.Injective (pullbackSectionTop i T) := by
    intro a b h
    apply full
    apply Scheme.Modules.inv_app_injective ((Scheme.Modules.pullbackComp j.toImage i).app T) (op ⊤)
    have middle := congrArg (pullbackSectionTop j.toImage ((Scheme.Modules.pullback i).obj T)) h
    exact (pullbackSectionTop_comp j.toImage i T a).trans
      (middle.trans (pullbackSectionTop_comp j.toImage i T b).symm)
  obtain ⟨Q,nz,eq,prod⟩ := image_lowRank i dy nd F ind eqs
  exact excl Q nz (eq.trans j.ker.ker_subschemeι.le) prod

/-- The degree calculation only uses a proper morphism. A positive cube
at most twice the minimal degree, together with the absence of two-product
relations, forces birationality onto the scheme image. -/
theorem birational_small_cube [IsIntegral X]
    (s : X ⟶ Spec (.of k)) [IsProper s] (dx : topologicalKrullDim X = 3)
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    {d : ℤ} (vol : selfIntersectionNumber k s (𝟙 X) 3 dx.le M = d)
    (pos : 0 < d) (bound : d ≤ 2 * ((m : ℤ) + 4))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k (m+6))) [IsProper j]
    (tri : j ≫ projToSpecCoeff k (m+6) = s)
    (pol : PanelG.RegularCut.cutTwist j 1 ≅ M)
    (lin : Function.Injective (pullbackSectionTop j (twistingSheaf (polyGrading k (m+6)) 1)))
    (excl : NoTwoProducts j) :
    topologicalKrullDim j.image = 3 ∧ IsBirational j.toImage := by
  letI : IsIntegral j.image := Stacks.Chow.isIntegral_image j
  letI hj : IsProper j.toImage := Stacks.Chow.isProper_toImage j
  letI : LocallyOfFiniteType j.toImage := hj.toLocallyOfFiniteType
  obtain ⟨dy,product⟩ := map_degree s dx M vol pos.ne' j tri pol
  have large := strict_image_degree j dy lin excl
  let δ := selfIntersectionNumber k (j.imageι ≫ projToSpecCoeff k (m+6)) (𝟙 _) 3 dy.le
    (PanelG.RegularCut.cutTwist j.imageι 1)
  let a := degreeOver j.toImage
  change (a : ℤ) * δ = d at product
  change (m : ℤ) + 4 < δ at large
  refine ⟨dy,(degree_one_iff_isBirational j.toImage).mp ?_⟩
  change a = 1
  by_contra ne
  have nz : a ≠ 0 := by
    intro h
    rw [h,Nat.cast_zero,zero_mul] at product
    exact pos.ne product
  have lower : 2 * δ ≤ d :=
    (mul_le_mul_of_nonneg_right (by omega : (2 : ℤ) ≤ (a : ℤ)) (by omega : 0 ≤ δ)).trans_eq product
  omega

end FanoThreefolds.PanelE.GenusBound.Point
