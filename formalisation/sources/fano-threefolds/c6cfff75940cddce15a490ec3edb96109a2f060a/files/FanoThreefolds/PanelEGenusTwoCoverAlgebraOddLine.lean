import FanoThreefolds.PanelEGenusTwoCoverAlgebraTarget
import FanoThreefolds.PanelBEmbeddingQuadrics

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Ample (tensorPowModule)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open Stacks.ProjectiveSpace.Cohomology

universe u
namespace FanoThreefolds.PanelE

private theorem cubicEvalThree (p : Polynomial ℚ) (degree : p.natDegree ≤ 3) :
    p.eval 3 = 10 * p.eval 1 - 20 * p.eval 0 + 15 * p.eval (-1) - 4 * p.eval (-2) := by
  have expand (z : ℚ) : p.eval z =
      p.coeff 0 + p.coeff 1 * z + p.coeff 2 * z ^ 2 + p.coeff 3 * z ^ 3 := by
    rw [Polynomial.eval_eq_sum_range' (n := 4) (by omega : p.natDegree < 4) z]
    simp [Finset.sum_range_succ]
  rw [expand 3, expand 1, expand 0, expand (-1), expand (-2)]
  ring

/-- Interpolation in twists −2 through 1 and vanishing in twist 3 compute the
sections of the actual third anticanonical power. -/
private theorem thirdPowerRank {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (anti : A ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X A)
    (volume : selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 2) :
    Module.finrank k (cohomologyOverField k s (tensorPowModule X A 3) 0) = 21 := by
  have vol := anticanonicalVolume_eq_twice_sections_sub_six s dim A anti ample
  have four : (Module.finrank k (globalSectionsOverField k s A) : ℤ) = 4 := by omega
  obtain ⟨zero, one, negOne, negTwo⟩ := anticanonicalPolarizedEulerFour s dim A anti ample
  rw [four] at one negTwo
  obtain ⟨p, deg, values, _⟩ := tensorEulerPolynomialWithDegree s 3 dim A
  have eval (n : ℤ) : p.eval (n : ℚ) = (linePowerEuler s A n : ℚ) := by
    let N := Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 A n
    exact (values n).trans (congrArg (fun z : ℤ => (z : ℚ))
      (@eulerCharacteristic_eq_of_iso k _ X s _ N (tensorPowModule X A n)
        (SheafOfModules.isCoherent_of_isInvertible k s N)
        (SheafOfModules.isCoherent_of_isInvertible k s _)
        (Stacks.PowerFamilyBridge.tensorPowerModuleIso X A n)))
  have interp := cubicEvalThree p (Polynomial.natDegree_le_iff_degree_le.mpr deg)
  have chi : (linePowerEuler s A 3 : ℚ) = 21 := by
    have e3 := eval 3
    have e1 := eval 1
    have e0 := eval 0
    have em1 := eval (-1)
    have em2 := eval (-2)
    rw [one] at e1
    rw [zero] at e0
    rw [negOne] at em1
    rw [negTwo] at em2
    norm_num only [Int.cast_ofNat, Int.cast_one, Int.cast_zero, Int.cast_neg] at e3 e1 e0 em1 em2
    linarith only [interp, e3, e1, e0, em1, em2]
  let P := tensorPowModule X A 3
  let : P.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k s P
  have count : linePowerEuler s A 3 = (Module.finrank k (cohomologyOverField k s P 0) : ℤ) := by
    simpa only [pow_zero, one_mul] using recognitionEulerSingle s P 0 (fun q hq =>
      anticanonicalPowerHigherVanishing s dim A anti ample 3 q (Nat.pos_of_ne_zero hq))
  have chiInt : linePowerEuler s A 3 = 21 := by exact_mod_cast chi
  exact_mod_cast count.symm.trans chiInt

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

/-- Twisting by three leaves exactly one odd section, determining the degree
of the kernel of the given retraction. -/
theorem genusTwoKernelIsoNegThree {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (anti : A ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X A)
    (volume : selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 2)
    (π : X ⟶ DoubleSolidBase k) [IsFinite π] (tri : π ≫ projToSpecCoeff k 3 = s)
    (pol : (Scheme.Modules.pullback π).obj (doubleSolidTwist k 1) ≅ A)
    (rank : Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2)
    (τ : (Scheme.Modules.pushforward π).obj (doubleCoverStructure X) ⟶
      doubleCoverStructure (DoubleSolidBase k))
    (hτ : doubleCoverUnitHom π ≫ τ = 𝟙 _) :
    Nonempty (kernel τ ≅ doubleSolidTwist k (-3)) := by
  have count : Module.finrank k (globalSectionsOverField k (π ≫ projToSpecCoeff k 3)
      ((Scheme.Modules.pullback π).obj (doubleSolidTwist k 3))) = 21 := by
    rw [tri, finrank_globalSectionsOverField]
    exact (finrank_cohomologyOverField_eq_of_iso k s
      (PanelB.polynomialPullbackTwistPower π A pol 3) 0).trans
      (thirdPowerRank s dim A anti ample volume)
  have even : Module.finrank k (globalSectionsOverField k (projToSpecCoeff k 3) (doubleSolidTwist k 3)) = 20 := by
    rw [finrank_globalSectionsOverField, (cohomologyOverFieldIsoRestrictScalarsCoeffScalar k 3
      (doubleSolidTwist k 3) 0).toLinearEquiv.finrank_eq]
    change Module.finrank k (twistCohomology k 3 (3 : ℤ) 0) = 20
    rw [(twistCohomologyIsoHomogeneous k 3 (3 : ℤ) (by decide)).toLinearEquiv.finrank_eq,
      MvPolynomial.finrank_homogeneousSubmodule, Fintype.card_fin]
    decide
  have inv := doubleCoverKernel_invertible π rank τ hτ
  obtain ⟨a, ⟨b⟩⟩ := Stacks.PicardUFD.exists_iso_twistingSheaf_general k 3 (kernel τ)
    ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 inv)
  change kernel τ ≅ doubleSolidTwist k a at b
  have split := doubleSolidPullbackTwist_rank π a 3
    (doubleCoverKernelSplitting π τ hτ ≪≫ biprod.mapIso (C := (DoubleSolidBase k).Modules)
      (Iso.refl (doubleCoverStructure (DoubleSolidBase k))) b)
  rw [split, even] at count
  have degree := doubleSolidTwistDegree_eq_zero_of_one_section k (a + 3) (by omega)
  obtain rfl : a = -3 := by omega
  exact ⟨b⟩

end FanoThreefolds.PanelE
