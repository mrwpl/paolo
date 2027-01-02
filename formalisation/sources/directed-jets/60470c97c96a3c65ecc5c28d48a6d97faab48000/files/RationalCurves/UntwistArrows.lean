import RationalCurves.SectionFamilyMono
import MiyaokaMori.AlgebraicGeometry.Modules.Tensor.TensorRightInvertibleEquivalence
import MiyaokaMori.AlgebraicGeometry.Modules.Tensor.TensorPowIsoSection

/-! Move the common twist to the source by the fully faithful
tensor functor. The chosen evaluation is fixed for the entire family. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open CategoryTheory.MonoidalCategory CategoryTheory.Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3600

namespace Arrows
variable {Z : Scheme.{u}}

variable (T : Z.Modules) [T.IsLineBundle]

theorem equiv : (tensorLeft T).IsEquivalence := by
  have : (tensorRight T).IsEquivalence := isEquivalence_tensorRight_of_isLineBundle T
  exact Functor.isEquivalence_of_iso (BraidedCategory.tensorLeftIsoTensorRight T).symm

def pair : T ⊗ dual T ≅ 𝟙_ Z.Modules :=
  (tensorIsoTensorObj T (dual T)).symm ≪≫ (SheafOfModules.IsLineBundle.tensor_dual_iso T).some

def coordinate (N : Z.Modules) (s : Γ(moduleTensor T N,⊤)) : dual T ⟶ N := by
  have := equiv T
  exact (tensorLeft T).preimage ((pair T).hom ≫ homOfSection _ s ≫ (tensorIsoTensorObj T N).hom)

theorem coordinate_spec (N : Z.Modules) (s : Γ(moduleTensor T N,⊤)) :
    (tensorLeft T).map (coordinate T N s) =
      (pair T).hom ≫ homOfSection _ s ≫ (tensorIsoTensorObj T N).hom := by
  have := equiv T
  exact Functor.map_preimage _ _

def scalar (t : Γ(T,⊤)) : dual T ⟶ 𝟙_ Z.Modules := by
  have := equiv T
  exact (tensorLeft T).preimage ((pair T).hom ≫ homOfSection _ t ≫ (ρ_ T).inv)

theorem scalar_spec (t : Γ(T,⊤)) :
    (tensorLeft T).map (scalar T t) = (pair T).hom ≫ homOfSection _ t ≫ (ρ_ T).inv := by
  have := equiv T
  exact Functor.map_preimage _ _

end Arrows
end
end RationalCurves.Ambient
