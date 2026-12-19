import FanoThreefolds.NativeGenusSixConstructionOrdinaryAdjunction
import FanoThreefolds.NativeGenusSixConstructionOrdinaryDegree
import FanoThreefolds.NativeGenusSixConstructionOrdinaryPicard
import FanoThreefolds.NativeGenusSixConstructionOrdinaryPrefix
import FanoThreefolds.NativeGenusSixConstructionCanonicalReflection
import FanoThreefolds.NativeGenusSixConstructionVolumeTen
import FanoThreefolds.NativeGenusSixConstructionTarget

open AlgebraicGeometry CategoryTheory
open FanoThreefolds.PanelB FanoThreefolds.PanelB.LinearSection
open FanoThreefolds.PanelG.RegularCut (cutTwist cutTwistInvertible)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u

namespace FanoThreefolds.PanelE.GenusSix

attribute [local instance] MvPolynomial.gradedAlgebra cutTwistInvertible recognitionDivisorInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

open Ordinary

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}

/-- The polarization identified by projection determines all integral twists
on the supplied source, including the canonical and anticanonical bundles. -/
private theorem quadric_modelConclusion (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 10))
    (v : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) [IsClosedImmersion v]
    [Smooth (v ≫ projToSpecCoeff k 9)] (c : Fin 3 × Fin 10 → k) (good : IsSmoothExpectedSection k c)
    (F : polyGrading k 9 2) (image : v.ker = prefixIdeal c 2 ⊔ formIdeal k 2 F)
    (pol : cutTwist j 1 ≅ cutTwist v 1) (d : topologicalKrullDim X = 3) :
    ModelConclusion (v ≫ projToSpecCoeff k 9) j := by
  let s := v ≫ projToSpecCoeff k 9
  let H := cutTwist j 1
  let w := canonicalBundle s
  let A := sheafDual w
  obtain ⟨e,triangle⟩ := quadric_divisor_iso v c F image
  obtain ⟨integral,⟨canV⟩⟩ := quadric_geometry v c good F e triangle d
  letI : IsIntegral X := integral
  letI proj : IsProjectiveVariety k s := section_projectiveVariety v
  letI : IsProper s := inferInstanceAs (IsProper (v ≫ projToSpecCoeff k 9))
  letI : MMP.Mori.IsVariety k s := proj.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 d
  letI hw : Stacks.Ample.IsInvertibleModule X w := Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3
  letI ha : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s d
  let can : w ≅ cutTwist j (-1) :=
    canV ≪≫ polynomialPullbackTwistPower v H pol.symm (-1) ≪≫
      (polynomialPullbackTwistPower j H (Iso.refl H) (-1)).symm
  let anti : A ≅ H := DirectionChart.anticanonical_of_inverseHyperplane s j can
  have ample : Scheme.Modules.IsAmple X H := Scheme.Modules.isAmple_of_iso pol.symm (sectionTwist_ample v)
  have cube : selfIntersectionNumber k s (𝟙 X) 3 d.le H = 10 :=
    (intersectionNumber_eq_of_forall_iso k s (𝟙 X) 3 d.le (fun _ => H) (fun _ => cutTwist v 1)
      (fun _ => ⟨pol⟩)).trans (quadric_degree v c good F e triangle d)
  have vol : selfIntersectionNumber k s (𝟙 X) 3 d.le A = 10 :=
    (intersectionNumber_eq_of_forall_iso k s (𝟙 X) 3 d.le (fun _ => A) (fun _ => H)
      (fun _ => ⟨anti⟩)).trans cube
  obtain ⟨hV,gen,rho⟩ := section_picard_numerical v d (quadric_twists_surjective v c good F e triangle d)
  let hH := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).2 (cutTwistInvertible j 1)
  have same := (X.picardClass_eq_iff H (sectionTwist v 1) hH hV).2 ⟨pol⟩
  refine ⟨proj,inferInstanceAs (Smooth s),integral,d,inferInstanceAs (IsProper s),
    cutTwistInvertible j 1,hw,ha,⟨can⟩,⟨anti⟩,ample,Scheme.Modules.isAmple_of_iso anti.symm ample,
    cube,vol,?_,hH,?_,rho,greatest_root_one_of_cube_ten s d.le A vol⟩
  · intro g
    rw [vol]
    omega
  · rw [same]
    exact gen

/-- All supplied-model invariants for a plane missing the vertex. -/
theorem ordinary_modelConclusion (s : X ⟶ Spec (.of k)) [Smooth s]
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 10)) [IsClosedImmersion j]
    (L : Fin 3 → One k 10) (Q : QuadraticSection L) (ind : LinearIndependent k L)
    (overField : j ≫ projToSpecCoeff k 10 = s) (image : j.ker = sectionIdeal L Q)
    (dim : topologicalKrullDim X = 3) (outside : Vertex.point k ∉ (linearIdeal L).support) :
    ModelConclusion s j := by
  obtain ⟨v,c,F,closed,good,base,ker,⟨pol⟩⟩ :=
    ordinary_prefix_presentation s j L Q ind outside overField image dim
  letI : IsClosedImmersion v := closed
  letI : Smooth (v ≫ projToSpecCoeff k 9) := (congrArg Smooth base).mpr (inferInstance : Smooth s)
  exact (congrArg (fun p => ModelConclusion p j) base).mp (quadric_modelConclusion j v c good F ker pol dim)

end FanoThreefolds.PanelE.GenusSix
