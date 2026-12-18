import FanoThreefolds.CubicIndex
import FanoThreefolds.HyperplaneIntersection
import FanoThreefolds.RecognitionProposal

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.Ample (tensorPowModule tensorPowModuleAddIso tensorPowModuleOneIso tensorPowModuleZeroIso)
universe u
namespace FanoThreefolds

@[instance_reducible] noncomputable local instance recognitionTwistsMonoidal (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

private noncomputable def powerProduct {X : Scheme.{u}} (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H] (a b c : ℤ) (e : a + b = c) :
    tensorPowModule X H a ⊗ tensorPowModule X H b ≅ tensorPowModule X H c :=
  tensorPowModuleAddIso X H a b ≪≫ eqToIso (congrArg (tensorPowModule X H) e)

/-- Negative powers are the actual dual sheaves of the corresponding positive powers. -/
theorem recognitionInversePowerIsoDual {X : Scheme.{u}} (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H] (n : ℤ) :
    Nonempty (tensorPowModule X H (-n) ≅ sheafDual (tensorPowModule X H n)) :=
  ⟨Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf X.presheaf X.ringCatSheaf.2
    (tensorPowModule X H n) (tensorPowModule X H (-n))
    (powerProduct H n (-n) 0 (by omega) ≪≫ tensorPowModuleZeroIso X H)⟩

/-- Tensoring by the canonical sheaf shifts every polarization power by minus two. -/
theorem recognitionCanonicalTensorPowerIso {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [hX : IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H)) (n : ℤ) :
    Nonempty (canonicalBundle s ⊗ tensorPowModule X H n ≅ tensorPowModule X H (n - 2)) := by
  let P := tensorPowModule X H
  let w := canonicalBundle s
  letI : MMP.Mori.IsVariety k s := hX.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 hd
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 w :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ w).2
      (Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3)
  let ev : sheafDual w ⊗ w ≅ 𝟙_ X.Modules :=
    @asIso _ _ _ _ (Stacks.SheafOfModules.evaluation X.presheaf X.ringCatSheaf.2 w)
      (Stacks.SheafOfModules.Invertible.isIso_evaluation X.presheaf X.ringCatSheaf.2 w)
  let e2 : P 2 ≅ H ⊗ H := (powerProduct H 1 1 2 (by decide)).symm ≪≫
    whiskerRightIso (tensorPowModuleOneIso X H) (P 1) ≪≫ whiskerLeftIso H (tensorPowModuleOneIso X H)
  let ew : P 2 ⊗ w ≅ 𝟙_ X.Modules := whiskerRightIso (e2 ≪≫ square.some.symm) w ≪≫ ev
  let iso : w ≅ P (-2) :=
    Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf X.presheaf X.ringCatSheaf.2
      (P 2) w ew ≪≫ (recognitionInversePowerIsoDual H 2).some.symm
  exact ⟨whiskerRightIso iso (P n) ≪≫ powerProduct H (-2) n (n-2) (by omega)⟩

/-- Third Euler difference in the inverse polarization. The sign comes from trilinearity. -/
theorem recognitionInverseCubeEuler {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (hd : topologicalKrullDim X = 3)
    (H : X.Modules) [hH : Stacks.Ample.IsInvertibleModule X H]
    [∀ n : ℤ, (tensorPowModule X H n).IsCoherent]
    (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3) :
    eulerCharacteristic k s (tensorPowModule X H (-3)) -
      3 * eulerCharacteristic k s (tensorPowModule X H (-2)) +
      3 * eulerCharacteristic k s (tensorPowModule X H (-1)) -
      eulerCharacteristic k s (tensorPowModule X H 0) = -3 := by
  let P := tensorPowModule X H
  let T := fun n : ℤ => P (-n)
  letI (a : ℤ) : (T a).IsCoherent := inferInstanceAs (tensorPowModule X H (-a)).IsCoherent
  letI : Stacks.Ample.IsInvertibleModule X (T 1) :=
    Stacks.Ample.isInvertibleModule_tensorPowModule X H (-1)
  have diff := selfIntersectionCube_eq_euler s hd.le T (tensorPowModuleZeroIso X H)
    (fun a => powerProduct H (-a) (-1) (-(a+1)) (by omega))
  let h := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).2 hH
  let t := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ (T 1)).2
    (inferInstanceAs (Stacks.Ample.IsInvertibleModule X (T 1)))
  have eq := Stacks.SheafOfModules.picardClass_eq_neg_of_isTrivial_tensorSheaf X H (T 1) h t
    (Stacks.SheafOfModules.isInvertible_schemeTensor X H (T 1) h t)
    ⟨whiskerRightIso (tensorPowModuleOneIso X H).symm (T 1) ≪≫
      powerProduct H 1 (-1) 0 (by decide) ≪≫ tensorPowModuleZeroIso X H⟩
  have num := cube_of_picardClass_eq_zsmul s hd.le (T 1) H (-1) (by
    rw [neg_one_zsmul]
    exact eq)
  rw [cube] at num
  exact diff.symm.trans (by simpa using num)
end FanoThreefolds
