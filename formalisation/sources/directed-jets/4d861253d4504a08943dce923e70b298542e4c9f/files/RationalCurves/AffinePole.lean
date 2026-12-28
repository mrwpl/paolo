import RationalCurves.NumericalAmpleStep
import MiyaokaMori.AlgebraicGeometry.Modules.Ample.Stacks01q3
import MiyaokaMori.AlgebraicGeometry.Modules.Stacks0892_QuasiAffineUnitAmple
import MiyaokaMori.AlgebraicGeometry.Modules.Stacks0892_AmpleTensorGloballyGenerated

/-! On an affine scheme any line is generated, by clearing denominators
in a local frame. This is the local input for starting the descent. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600

variable {X : Scheme.{u}} [IsAffine X] (L : X.Modules) [L.IsLineBundle]

theorem affine_free : Free L := by
  intro x
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let t : Γ(O,⊤) := (1 : Γ(X,⊤))
  have ht : O.nonvanishingLocus t = ⊤ :=
    (nonvanishingLocus_unit_eq_basicOpen (X := X) 1).trans (X.basicOpen_of_isUnit isUnit_one)
  obtain ⟨a,b,s,hx⟩ := exists_section_tensor_tensorPow_mem_nonvanishingLocus_of_isAffineOpen O L t
    (by rw [ht]; exact isAffineOpen_top X) (x := x) (by rw [ht]; trivial)
  let u : Scheme.Modules.tensor (Scheme.Modules.tensor O (tensorPow O a)) O ≅ O :=
    tensorCongrLeftIso (unitTensorLeftIso _ ≪≫ trivial_power (Iso.refl O) a) O ≪≫ unitTensorLeftIso O
  let e := tensorCongrRightIso L (trivial_power u b) ≪≫ tensorUnitIso L
  exact ⟨e.hom.app ⊤ s,by rwa [nonvanishingLocus_iso]⟩

theorem affine_ample : IsAmple L := by
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  have h := IsAmple.tensor_of_forall_not_isZeroAt O L (IsAmple.unit_of_isQuasiAffine X)
    (fun x => affine_free L x)
  exact IsAmple.of_iso (unitTensorLeftIso L) h

end
end RationalCurves.Positivity
