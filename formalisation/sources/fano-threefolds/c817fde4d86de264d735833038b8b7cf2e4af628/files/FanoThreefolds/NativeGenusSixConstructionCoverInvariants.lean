import FanoThreefolds.NativeGenusSixConstructionCanonicalReflection
import FanoThreefolds.NativeGenusSixConstructionCoverRanks
import FanoThreefolds.NativeGenusSixConstructionVolumeTen
import FanoThreefolds.PanelBProposal
import FanoThreefolds.PanelEResidualSmallAmpleHyperplane
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.AlgClosedField
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFreeProper

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelG.RegularCut (cutTwist cutTwistInvertible)

universe u

namespace FanoThreefolds.PanelE.GenusSix

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

/-- The invariants of the given polarized threefold which are already determined
by its cover, including the exact integral divisibility of the anticanonical line. -/
def PolarizationInvariants (s : X ⟶ Spec (.of k)) (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 10)) : Prop :=
  let H := cutTwist j 1
  let w := canonicalBundle s
  let A := sheafDual w
  IsProjectiveVariety k s ∧ Smooth s ∧ IsIntegral X ∧
    ∃ (d : topologicalKrullDim X = 3) (_ : IsProper s) (_ : Stacks.Ample.IsInvertibleModule X H)
      (_ : Stacks.Ample.IsInvertibleModule X w) (a : Stacks.Ample.IsInvertibleModule X A),
      Nonempty (w ≅ cutTwist j (-1)) ∧ Nonempty (A ≅ H) ∧
      Scheme.Modules.IsAmple X H ∧ Scheme.Modules.IsAmple X A ∧
      selfIntersectionNumber k s (𝟙 X) 3 d.le H = 10 ∧ selfIntersectionNumber k s (𝟙 X) 3 d.le A = 10 ∧
      (∀ g : ℤ, selfIntersectionNumber k s (𝟙 X) 3 d.le A = 2*g-2 ↔ g=6) ∧
      IsGreatest {n : ℤ | 0 < n ∧ ∃ c : X.picardGroup, X.picardClass A
        ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 a) = n • c} 1

namespace DirectionChart

attribute [local instance] cutTwistInvertible recognitionDivisorInvertible

/-- A polarized morphism compares all its actual projective twists over the original field. -/
noncomputable def coverSourceTwist {m n : ℕ} (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)) (π : X ⟶ Y)
    (pol : (Scheme.Modules.pullback π).obj (cutTwist i 1) ≅ cutTwist j 1) (a : ℤ) :
    (Scheme.Modules.pullback π).obj (cutTwist i a) ≅ cutTwist j a := by
  let H := cutTwist i 1
  let L := (Scheme.Modules.pullback π).obj H
  letI : Stacks.Ample.IsInvertibleModule X L := isInvertible_pullbackObj π H
  exact (Scheme.Modules.pullback π).mapIso (PanelB.polynomialPullbackTwistPower i H (Iso.refl H) a) ≪≫
    Stacks.AlgebraicGeometry.HyperplaneTwistSequence.pullbackTensorPowModuleIntIso π H a ≪≫
    (PanelB.polynomialPullbackTwistPower j L pol.symm a).symm

/-- Transfer from the same rank-two polarized morphism to the original smooth source. -/
theorem invariants_of_polarized_cover [IsAlgClosed k] [CharZero k]
    (s : X ⟶ Spec (.of k)) [Smooth s]
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 10)) [IsClosedImmersion j]
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) (π : X ⟶ Y)
    (base : PanelB.DegreeFiveConclusion i) (triangle : π ≫ i ≫ projToSpecCoeff k 9 = s)
    (rank : Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2)
    (pol : (Scheme.Modules.pullback π).obj (cutTwist i 1) ≅ cutTwist j 1)
    (split : (Scheme.Modules.pushforward π).obj ((Scheme.Modules.pullback π).obj (cutTwist i 1)) ≅
      cutTwist i 1 ⊞ _root_.SheafOfModules.unit Y.ringCatSheaf) : PolarizationInvariants s j := by
  subst s
  let q := i ≫ projToSpecCoeff k 9
  let p := π ≫ q
  let H := cutTwist j 1
  let w := canonicalBundle p
  let A := sheafDual w
  obtain ⟨projY, smoothY, intY, dY, properY, _, _, _, ⟨wY⟩, _, ampleY, _, volY, _⟩ := base
  letI : IsProjectiveVariety k q := projY
  letI : Smooth q := smoothY
  letI : IsProper q := properY
  letI : IsIntegral Y := intY
  letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2 := rank
  letI : IsFinite π := Stacks.Morphisms.isFinite_of_isFiniteLocallyFreeOfRank π 2
  letI : Surjective π := Stacks.Morphisms.surjective_of_isFiniteLocallyFreeOfRank π 2 (by decide)
  letI : Smooth p := inferInstanceAs (Smooth (π ≫ i ≫ projToSpecCoeff k 9))
  letI : ConnectedSpace X := connected_of_hyperplane_splitting i π split q dY ampleY
  letI : IsIntegral X := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth p
  letI : IsVariety k p := {}
  have πproj := isProjectiveMorphism_of_isFinite π (cutTwist i 1)
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple Y _).1 ampleY)
  letI projX : IsProjectiveVariety k p := (isProjectiveVariety_iff k p).2 ⟨inferInstance, πproj.comp projY.isProjective⟩
  letI : IsProper p := isProper_of_isProjectiveMorphism p projX.isProjective
  have d := (topologicalKrullDim_eq_of_isFinite_of_isDominant π).trans dY
  letI : MMP.Mori.IsVariety k p := projX.toIsVariety
  letI : SmoothOfRelativeDimension 3 p := MMP.Intersection.smoothOfRelativeDimension_of_isVariety p 3 d
  letI hw : Stacks.Ample.IsInvertibleModule X w := Stacks.Discriminant.isInvertible_relativeDifferentialForms p 3
  letI ha : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible p d
  have ample : Scheme.Modules.IsAmple X H := smallAmpleHyperplane_ample j
  have reflection (n : ℤ) : Module.finrank k (cohomologyOverField k p (cutTwist j (-(n+1))) 3) =
      Module.finrank k (cohomologyOverField k p (cutTwist j n) 0) :=
    (finrank_cohomologyOverField_eq_of_iso k p (coverSourceTwist i j π pol (-(n+1))).symm 3).trans
      ((cover_top_reflection i π split q dY wY n).trans
        (finrank_cohomologyOverField_eq_of_iso k p (coverSourceTwist i j π pol n) 0))
  obtain ⟨can⟩ := inverseHyperplane_of_reflection p j d ample reflection
  let anti : A ≅ H := anticanonical_of_inverseHyperplane p j can
  have degree := Stacks.Morphisms.eq_degreeOver_of_isFiniteLocallyFreeOfRank π 2
  have cube : selfIntersectionNumber k p (𝟙 X) 3 d.le H = 10 := by
    calc
      _ = selfIntersectionNumber k p (𝟙 X) 3 d.le ((Scheme.Modules.pullback π).obj (cutTwist i 1)) :=
        intersectionNumber_eq_of_forall_iso k p (𝟙 X) 3 d.le (fun _ => H)
          (fun _ => (Scheme.Modules.pullback π).obj (cutTwist i 1)) (fun _ => ⟨pol.symm⟩)
      _ = (degreeOver π : ℤ) * selfIntersectionNumber k q (𝟙 Y) 3 dY.le (cutTwist i 1) :=
        selfIntersectionNumber_pullback_of_isDominant k p q π rfl 3 d dY _
      _ = 10 := by
        have v : selfIntersectionNumber k q (𝟙 Y) 3 dY.le (cutTwist i 1) = 5 := volY
        rw [← degree, v]
        decide
  have vol : selfIntersectionNumber k p (𝟙 X) 3 d.le A = 10 :=
    (intersectionNumber_eq_of_forall_iso k p (𝟙 X) 3 d.le (fun _ => A) (fun _ => H) (fun _ => ⟨anti⟩)).trans cube
  refine ⟨projX, inferInstanceAs (Smooth p), inferInstance, d, inferInstanceAs (IsProper p),
    cutTwistInvertible j 1, hw, ha, ⟨can⟩, ⟨anti⟩, ample, Scheme.Modules.isAmple_of_iso anti.symm ample,
    cube, vol, ?_, greatest_root_one_of_cube_ten p d.le A vol⟩
  intro g
  rw [vol]
  omega

end DirectionChart
end FanoThreefolds.PanelE.GenusSix
