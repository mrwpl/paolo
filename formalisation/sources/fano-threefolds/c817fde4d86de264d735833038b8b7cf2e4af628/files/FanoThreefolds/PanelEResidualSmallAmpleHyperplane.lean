import StacksFrontier.AlgebraicGeometry.AmplePositivePower.Basic
import StacksFrontier.AlgebraicGeometry.AmplePullback.Basic
import StacksFrontier.AlgebraicGeometry.InvertiblePullback.Basic
import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf
import StacksFrontier.AlgebraicGeometry.ProjTwistRank.Basic

open AlgebraicGeometry CategoryTheory
open Stacks.Ample (tensorPowModule)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE

noncomputable abbrev smallAmpleHyperplane {k : Type u} [Field k] {X : Scheme.{u}} {n : ℕ}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)) : X.Modules :=
  (Scheme.Modules.pullback j).obj
    (AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf (polyGrading k n) 1)

instance smallAmpleHyperplane_invertible {k : Type u} [Field k] {X : Scheme.{u}} {n : ℕ}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)) :
    Stacks.Ample.IsInvertibleModule X (smallAmpleHyperplane j) := by
  let P : Scheme.{u} := AlgebraicGeometry.Proj (polyGrading k n)
  let O1 : P.Modules := AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf (polyGrading k n) 1
  letI : Stacks.Ample.IsInvertibleModule P O1 :=
    (Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k n) 1)
  exact Stacks.InvertiblePullback.isInvertibleModule_schemeModulesPullback j O1

theorem smallAmpleHyperplane_ample {k : Type u} [Field k] {X : Scheme.{u}} {n : ℕ}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion j] :
    Scheme.Modules.IsAmple X (smallAmpleHyperplane j) := by
  let G := polyGrading k n
  let P : Scheme.{u} := AlgebraicGeometry.Proj G
  let O1 : P.Modules := AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf G 1
  letI : Stacks.Ample.IsInvertibleModule P O1 :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf G
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k n) 1
  apply (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X (smallAmpleHyperplane j)).2
  exact Stacks.AmplePullback.isAmple_modulePullback_of_isClosedImmersion j O1
    (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k n)

theorem smallAmple_of_hyperplanePower {k : Type u} [Field k] {X : Scheme.{u}} {n : ℕ}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion j]
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] (m : ℕ) (hm : 0 < m)
    (e : tensorPowModule X A (m : ℤ) ≅ smallAmpleHyperplane j) : Scheme.Modules.IsAmple X A := by
  apply (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X A).2
  apply (Stacks.AmplePositivePower.isAmple_iff_isAmple_tensorPowModule A m hm).2
  exact (Stacks.RelativeVeryAmple.isAmple_congr _ _ e).2
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X (smallAmpleHyperplane j)).1 (smallAmpleHyperplane_ample j))

end FanoThreefolds.PanelE
