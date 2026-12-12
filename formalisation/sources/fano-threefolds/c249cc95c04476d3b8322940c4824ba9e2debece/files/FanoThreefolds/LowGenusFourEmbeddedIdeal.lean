import FanoThreefolds.LowGenusCutIdeal
import FanoThreefolds.LowGenusFourRegularEquations
import FanoThreefolds.PanelEGenusThreeImage

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelG.RegularCut

universe u
namespace FanoThreefolds.PanelE.LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] cutBaseInvertible cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
variable {k : Type u} [Field k]

private theorem quadricCubicTower (Q : polyGrading k 5 2) (F : polyGrading k 5 3)
    (reg : GenusFour.RegularPair Q F) :
    CutTower k 5 (GenusFour.pairIdeal Q F).subschemeι [⟨2,Q⟩,⟨3,F⟩] := by
  let a : Form k 5 := ⟨2,Q⟩
  let b : Form k 5 := ⟨3,F⟩
  have first : formsIdeal [a] = equationIdeal Q := by
    simpa only [List.nil_append,formsIdeal_nil,bot_sup_eq] using formsIdeal_snoc [] a
  have last : formsIdeal [a,b] = GenusFour.pairIdeal Q F := by
    change formsIdeal ([a] ++ [b]) = _
    rw [formsIdeal_snoc,first]
    rfl
  have tower := cutTower_of_prefix_regular (k := k) (N := 5)
    regular_cutSection_of_regular_append [a,b] reg
  exact cutTower_of_same_kernel _ _ tower (by rw [Scheme.IdealSheafData.ker_subschemeι,
    Scheme.IdealSheafData.ker_subschemeι,last])

private theorem sameEuler_quadricCubic (q a : polyGrading k 5 2) (f b : polyGrading k 5 3)
    (r : GenusFour.RegularPair q f) (s : GenusFour.RegularPair a b) (n : ℤ) :
    projectiveCutEuler (GenusFour.pairIdeal q f).subschemeι n =
      projectiveCutEuler (GenusFour.pairIdeal a b).subschemeι n :=
  (projectiveCutEuler_tower (quadricCubicTower q f r) n).trans
    (projectiveCutEuler_tower (quadricCubicTower a b s) n).symm

set_option maxHeartbeats 1000000 in
/-- The quadratic and cubic equations account for the entire closed
anticanonical image. The smooth reference (2,3) is defined over the same k. -/
theorem genusFour_ideal_of_complete_embedding [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) (v : AtVolume s dim 6)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) [IsClosedImmersion j]
    (comp : CompletePolarization s j) : ∃ (Q : polyGrading k 5 2) (F : polyGrading k 5 3),
      GenusFour.RegularPair Q F ∧ j.ker = GenusFour.pairIdeal Q F := by
  obtain ⟨Q,F,reg,incl⟩ := genusFour_regular_equations s dim v j comp
  have n := (sectionRanks s dim v).1
  obtain ⟨tri,⟨pol⟩,_⟩ := comp
  subst s
  let s := j ≫ projToSpecCoeff k 5
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  have six : Module.finrank k (globalSectionsOverField k s A) = 6 := by
    change 2 * (Module.finrank k (globalSectionsOverField k s A) : ℤ) = 6+6 at n
    omega
  let a := GenusFour.exampleQuadric k
  let b := GenusFour.exampleCubic k
  let J := GenusFour.pairIdeal a b
  let e := J.subschemeι
  let p := e ≫ projToSpecCoeff k 5
  let H := cutTwist e 1
  have reg₀ : GenusFour.RegularPair a b := GenusFour.example_regular k
  obtain ⟨proj,sm,_,d₀,_,invH,_,_,_,⟨anti₀⟩,ample₀,_,_,_,_,six₀,_⟩ :=
    GenusFour.modelStatement_proved k J.subscheme e a b reg₀ J.ker_subschemeι (GenusFour.example_smooth k)
  letI : IsProjectiveVariety k p := proj
  letI : Smooth p := sm
  letI : Stacks.Ample.IsInvertibleModule J.subscheme H := invH
  refine ⟨Q,F,reg,ideal_eq_of_projectiveCutEuler j _ incl ?_⟩
  intro t _
  have refEuler : projectiveCutEuler e (t : ℤ) = linePowerEuler p H (t : ℤ) :=
    @eulerCharacteristic_eq_of_iso k _ _ p _ (cutTwist e (t : ℤ)) (Stacks.Ample.tensorPowModule _ H (t : ℤ))
      (SheafOfModules.isCoherent_of_isInvertible k p _) (SheafOfModules.isCoherent_of_isInvertible k p _)
      (projectiveCutPower e H (Iso.refl H) _)
  have ownEuler : projectiveCutEuler j (t : ℤ) = linePowerEuler s A (t : ℤ) :=
    @eulerCharacteristic_eq_of_iso k _ _ s _ (cutTwist j (t : ℤ)) (Stacks.Ample.tensorPowModule _ A (t : ℤ))
      (SheafOfModules.isCoherent_of_isInvertible k s _) (SheafOfModules.isCoherent_of_isInvertible k s _)
      (projectiveCutPower j A pol _)
  exact (sameEuler_quadricCubic Q a F b reg reg₀ t).trans (refEuler.trans
    ((anticanonicalEuler_eq_of_sectionRank_eq p s d₀ dim H A anti₀.symm (Iso.refl A)
      ample₀ v.1 (six₀.trans six.symm) t).trans ownEuler.symm))

end FanoThreefolds.PanelE.LowGenus
