import FanoThreefolds.PanelGIndexBoundTarget
import FanoThreefolds.PanelBRestartBoundCombined

open CategoryTheory AlgebraicGeometry MonoidalCategory
open Stacks.Ample (tensorPowModule tensorPowModuleAddIso tensorPowModuleZeroIso)
open Stacks.SheafOfModules (schemeTensorPower)

universe u
namespace FanoThreefolds.PanelG

@[instance_reducible] noncomputable local instance indexBoundMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- The supplied anticanonical root identifies the canonical bundle itself with the
opposite integral power in the power family used for ampleness and cohomology. -/
private theorem canonicalIsoInverseRoot {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [hX : IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
    [anti : Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s))]
    (r : ℤ) (root : Nonempty (sheafDual (canonicalBundle s) ≅ schemeTensorPower X H hH r)) :
    Nonempty (canonicalBundle s ≅ tensorPowModule X H (-r)) := by
  let W := canonicalBundle s
  let A := sheafDual W
  let P := tensorPowModule X H
  letI : MMP.Mori.IsVariety k s := hX.toIsVariety
  letI : SmoothOfRelativeDimension 3 s :=
    MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 hd
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 W :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ W).2
      (Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3)
  let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 anti
  have coeff := (tensorPowerIso_iff_picardClass_eq_zsmul A H a hH r).1 root
  obtain ⟨e⟩ := (X.picardClass_eq_iff A (P r) a _).1
    (coeff.trans (PanelB.DegreeBound.amplePower_picardClass H r).symm)
  let ev : A ⊗ W ≅ 𝟙_ X.Modules :=
    @asIso _ _ _ _ (Stacks.SheafOfModules.evaluation X.presheaf X.ringCatSheaf.2 W)
      (Stacks.SheafOfModules.Invertible.isIso_evaluation X.presheaf X.ringCatSheaf.2 W)
  let cancel : P r ⊗ W ≅ 𝟙_ X.Modules := whiskerRightIso e.symm W ≪≫ ev
  exact ⟨Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf X.presheaf
    X.ringCatSheaf.2 (P r) W cancel ≪≫ (recognitionInversePowerIsoDual H r).some.symm⟩

/-- The Euler characteristic is one at exponent zero and vanishes at the
integral exponents strictly between the canonical and trivial powers. -/
theorem eulerValuesOfAnticanonicalRoot {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
    [Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s))]
    [∀ n : ℤ, (tensorPowModule X H n).IsCoherent] (ample : Scheme.Modules.IsAmple X H)
    (r : ℤ) (hr : 0 < r)
    (root : Nonempty (sheafDual (canonicalBundle s) ≅ schemeTensorPower X H hH r)) :
    eulerCharacteristic k s (tensorPowModule X H 0) = 1 ∧
      ∀ j : ℤ, 0 < j → j < r → eulerCharacteristic k s (tensorPowModule X H (-j)) = 0 := by
  let P := tensorPowModule X H
  obtain ⟨canonical⟩ := canonicalIsoInverseRoot s hd H hH r root
  have ampPower (n : ℤ) (hn : 0 < n) : Stacks.Ample.IsAmple X (P n) := by
    lift n to ℕ using hn.le
    exact Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H n (by omega)
      ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).1 ample)
  have euler (n : ℤ) (hn : 0 < r + n) :
      eulerCharacteristic k s (P n) = (Module.finrank k (cohomologyOverField k s (P n) 0) : ℤ) := by
    let shift : canonicalBundle s ⊗ P (r+n) ≅ P n :=
      whiskerRightIso canonical (P (r+n)) ≪≫ tensorPowModuleAddIso X H (-r) (r+n) ≪≫
        eqToIso (congrArg P (by omega : -r + (r+n) = n))
    simpa only [pow_zero, one_mul] using recognitionEulerSingle s (P n) 0
      (fun q hq => recognitionCanonicalTwistVanishing s hd (P (r+n)) (ampPower _ hn)
        shift q (Nat.pos_of_ne_zero hq))
  constructor
  · letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
    have rank := (finrank_cohomologyOverField_eq_of_iso k s (tensorPowModuleZeroIso X H) 0).trans
      (recognitionConstantRank s)
    rw [euler 0 (by omega)]
    exact_mod_cast rank
  · intro j hj hjr
    letI : Subsingleton (cohomologyOverField k s (P (-j)) 0) :=
      recognitionNegativeCohomology s hd (P j) (ampPower j hj)
        (recognitionInversePowerIsoDual H j).some 0 (by decide)
    rw [euler (-j) (by omega), Module.finrank_zero_of_subsingleton, Nat.cast_zero]

end FanoThreefolds.PanelG
