import FanoThreefolds.RecognitionSectionsCohomology
import FanoThreefolds.RecognitionTwists
import StacksFrontier.AlgebraicGeometry.AmplePositivePower.Basic

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.Ample (tensorPowModule tensorPowModuleOneIso tensorPowModuleZeroIso)

universe u
namespace FanoThreefolds

@[instance_reducible] noncomputable local instance recognitionSectionsMonoidal
    (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
  [IsProjectiveVariety k s] [Smooth s] (hd : topologicalKrullDim X = 3)
  (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]

private theorem powerAmple (ample : Scheme.Modules.IsAmple X H) (m : ℕ) (hm : 0 < m) :
    Stacks.Ample.IsAmple X (tensorPowModule X H (m : ℤ)) :=
  Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H m hm
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).mp ample)

private theorem zeroPowerRank [IsAlgClosed k] :
    Module.finrank k (cohomologyOverField k s (tensorPowModule X H 0) 0) = 1 := by
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  exact (finrank_cohomologyOverField_eq_of_iso k s (tensorPowModuleZeroIso X H) 0).trans
    (recognitionConstantRank s)

variable [CharZero k] (ample : Scheme.Modules.IsAmple X H)
  (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))

include hd ample square in
/-- In this polarization, the Euler characteristic of the inverse of any positive power
is minus the dimension of the sections of the power two lower. -/
theorem recognitionEulerInversePower (m : ℕ) (hm : 0 < m) :
    letI := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s
      (tensorPowModule X H (-(m : ℤ)))
    eulerCharacteristic k s (tensorPowModule X H (-(m : ℤ))) =
      -(Module.finrank k (cohomologyOverField k s (tensorPowModule X H ((m : ℤ) - 2)) 0) : ℤ) := by
  letI := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s
    (tensorPowModule X H (-(m : ℤ)))
  exact recognitionEulerNegativeDual s hd (tensorPowModule X H (m : ℤ)) (powerAmple H ample m hm)
    (recognitionInversePowerIsoDual H (m : ℤ)).some
    (recognitionCanonicalTensorPowerIso s hd H square (m : ℤ)).some

include hd ample square in
/-- The inverse square of the polarization has Euler characteristic minus one. -/
theorem recognitionEulerInverseSquare [IsAlgClosed k] :
    letI := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s (tensorPowModule X H (-2))
    eulerCharacteristic k s (tensorPowModule X H (-2)) = -1 := by
  apply (recognitionEulerInversePower s hd H ample square 2 (by decide)).trans
  change -(Module.finrank k (cohomologyOverField k s (tensorPowModule X H 0) 0) : ℤ) = -1
  rw [zeroPowerRank s H, Nat.cast_one]

include hd ample square in
/-- For an intrinsic degree-three polarization with anticanonical square, the actual
space of sections of the given line bundle has dimension five over the original field. -/
theorem recognitionSectionCount [IsAlgClosed k]
    (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3) :
    Module.finrank k (globalSectionsOverField k s H) = 5 := by
  let P := tensorPowModule X H
  letI powerCoherent (n : ℤ) : (tensorPowModule X H n).IsCoherent :=
    AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s _
  have constantRank := zeroPowerRank s H
  have eulerZero : eulerCharacteristic k s (P 0) = 1 := by
    have van (q : ℕ) (hq : q ≠ 0) : Subsingleton (cohomologyOverField k s (P 0) q) :=
      recognitionCanonicalTwistVanishing s hd (P 2) (powerAmple H ample 2 (by decide))
        (recognitionCanonicalTensorPowerIso s hd H square 2).some q (Nat.pos_of_ne_zero hq)
    rw [recognitionEulerSingle s (P 0) 0 van, pow_zero, one_mul]
    exact_mod_cast constantRank
  have eulerNegOne : eulerCharacteristic k s (P (-1)) = 0 := by
    haveI : Subsingleton (cohomologyOverField k s (P (-1)) 0) :=
      recognitionNegativeCohomology s hd (P 1) (powerAmple H ample 1 (by decide))
        (recognitionInversePowerIsoDual H 1).some 0 (by decide)
    apply (recognitionEulerInversePower s hd H ample square 1 (by decide)).trans
    change -(Module.finrank k (cohomologyOverField k s (P (-1)) 0) : ℤ) = 0
    simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, neg_zero]
  have eulerNegTwo : eulerCharacteristic k s (P (-2)) = -1 :=
    recognitionEulerInverseSquare s hd H ample square
  have eulerNegThree : eulerCharacteristic k s (P (-3)) =
      -(Module.finrank k (cohomologyOverField k s H 0) : ℤ) := by
    apply (recognitionEulerInversePower s hd H ample square 3 (by decide)).trans
    change -(Module.finrank k (cohomologyOverField k s (P 1) 0) : ℤ) = _
    rw [finrank_cohomologyOverField_eq_of_iso k s (tensorPowModuleOneIso X H) 0]
  have eq := recognitionInverseCubeEuler s hd H cube
  change eulerCharacteristic k s (P (-3)) - 3 * eulerCharacteristic k s (P (-2)) +
    3 * eulerCharacteristic k s (P (-1)) - eulerCharacteristic k s (P 0) = -3 at eq
  rw [eulerNegThree, eulerNegTwo, eulerNegOne, eulerZero] at eq
  rw [finrank_globalSectionsOverField]
  omega

end FanoThreefolds
