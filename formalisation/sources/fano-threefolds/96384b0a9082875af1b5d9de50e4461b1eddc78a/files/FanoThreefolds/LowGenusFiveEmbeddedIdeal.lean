import FanoThreefolds.LowGenusCutIdeal
import FanoThreefolds.PanelEGenusFiveFamily
import FanoThreefolds.PanelEGenusThreeImage

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelG.RegularCut
universe u
namespace FanoThreefolds.PanelE.LowGenus
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] cutBaseInvertible cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

theorem genusFive_regularTriple_sameEuler (a b c q r t : polyGrading k 6 2)
    (reg : GenusFive.RegularTriple a b c) (reg' : GenusFive.RegularTriple q r t) (n : ℤ) :
    projectiveCutEuler (GenusFive.tripleIdeal a b c).subschemeι n =
    projectiveCutEuler (GenusFive.tripleIdeal q r t).subschemeι n := by
  have t₁ := GenusFive.modelTower _ a b c reg (GenusFive.tripleIdeal a b c).ker_subschemeι
  have t₂ := GenusFive.modelTower _ q r t reg' (GenusFive.tripleIdeal q r t).ker_subschemeι
  exact (projectiveCutEuler_tower t₁ n).trans (projectiveCutEuler_tower t₂ n).symm

set_option maxHeartbeats 1000000 in
/-- Once three independent equations of the embedded anticanonical threefold are
known to form a regular sequence, their Cartier cuts give the entire scheme ideal.
The smooth reference intersection is taken over the original field. -/
theorem genusFive_ideal_of_polarized_embedding {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsClosedImmersion j]
    [IsProjectiveVariety k (j ≫ projToSpecCoeff k 6)] [Smooth (j ≫ projToSpecCoeff k 6)]
    (dim : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle (j ≫ projToSpecCoeff k 6))) (ample : Scheme.Modules.IsAmple X H)
    (pol : cutTwist j 1 ≅ H)
    (seven : Module.finrank k (globalSectionsOverField k (j ≫ projToSpecCoeff k 6) H) = 7)
    (q r t : polyGrading k 6 2) (reg : GenusFive.RegularTriple q r t)
    (inc : GenusFive.tripleIdeal q r t ≤ j.ker) : j.ker = GenusFive.tripleIdeal q r t := by
  let a := GenusFive.exampleForm k 0
  let b := GenusFive.exampleForm k 1
  let c := GenusFive.exampleForm k 2
  let J := GenusFive.tripleIdeal a b c
  let e := J.subschemeι
  let p := e ≫ projToSpecCoeff k 6
  let L := cutTwist e 1
  have reg₀ : GenusFive.RegularTriple a b c :=
    GenusFive.Family.regularTriple_of_mem_goodOpen k a b c (GenusFive.Family.example_mem_goodOpen k)
  obtain ⟨projective,sm,_,dim₀,_,invL,_,_,_,⟨anti₀⟩,ample₀,_,_,_,_,seven₀,_⟩ :=
    GenusFive.modelStatement_proved k J.subscheme e a b c reg₀ J.ker_subschemeι (GenusFive.example_smooth k)
  letI : IsProjectiveVariety k p := projective
  letI : Smooth p := sm
  letI : Stacks.Ample.IsInvertibleModule J.subscheme L := invL
  apply ideal_eq_of_projectiveCutEuler j _ inc
  intro n _
  have refEuler : projectiveCutEuler e (n:ℤ) = linePowerEuler p L (n:ℤ) :=
    @eulerCharacteristic_eq_of_iso k _ _ p _ (cutTwist e (n:ℤ)) (Stacks.Ample.tensorPowModule _ L (n:ℤ))
      (SheafOfModules.isCoherent_of_isInvertible k p _) (SheafOfModules.isCoherent_of_isInvertible k p _)
      (projectiveCutPower e L (Iso.refl _) _)
  let s := j ≫ projToSpecCoeff k 6
  have thisEuler : projectiveCutEuler j (n:ℤ) = linePowerEuler s H (n:ℤ) :=
    @eulerCharacteristic_eq_of_iso k _ _ s _ (cutTwist j (n:ℤ)) (Stacks.Ample.tensorPowModule _ H (n:ℤ))
      (SheafOfModules.isCoherent_of_isInvertible k s _) (SheafOfModules.isCoherent_of_isInvertible k s _)
      (projectiveCutPower j H pol _)
  exact (genusFive_regularTriple_sameEuler q r t a b c reg reg₀ n).trans
    (refEuler.trans ((anticanonicalEuler_eq_of_sectionRank_eq p s dim₀ dim L H anti₀.symm anti
      ample₀ ample (seven₀.trans seven.symm) n).trans thisEuler.symm))

end FanoThreefolds.PanelE.LowGenus
