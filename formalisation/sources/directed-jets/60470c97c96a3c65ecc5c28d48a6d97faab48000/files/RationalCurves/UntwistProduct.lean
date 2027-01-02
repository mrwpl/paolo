import RationalCurves.UntwistArrows
import MiyaokaMori.AlgebraicGeometry.Modules.Algebra.AlgebraMapToPushforwardMorphismLevel

/-! For a factored section the untwisted coordinate factors through
the structure sheaf, with exactly the prescribed second factor. -/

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

variable (T N : Z.Modules) (t : Γ(T,⊤)) (s : Γ(N,⊤))

theorem on_one (U : Z.Opens) :
    Scheme.Modules.Hom.app (M := 𝟙_ Z.Modules) (homOfSection T t) U (1 : Γ(Z,U)) = T.res le_top t :=
  homOfSection_app_one _ _ _

theorem tensor_map :
    homOfSection T t ≫ (ρ_ T).inv ≫ (T ◁ homOfSection N s) ≫ (tensorIsoTensorObj T N).inv =
      homOfSection _ (moduleTensorSection t s) := by
  apply unit_hom_ext
  intro U
  simp only [Hom.comp_app]
  change (tensorIsoTensorObj T N).inv.app U ((T ◁ homOfSection N s).app U
    ((ρ_ T).inv.app U (Scheme.Modules.Hom.app (M := 𝟙_ Z.Modules) (homOfSection T t) U (1 : Γ(Z,U))))) = _
  rw [on_one,rightUnitor_inv_app_eq_tensorSections]
  erw [whiskerLeft_app_tensorSections T (B := 𝟙_ Z.Modules) (homOfSection N s)
    U (T.res le_top t) (1 : Γ(Z,U)),on_one N s U,tensorIsoTensorObj_inv_app_tensorSections,
    on_one,Fibre.tensor_res]

variable [T.IsLineBundle] in
theorem product :
    coordinate T N (moduleTensorSection t s) = scalar T t ≫ homOfSection N s := by
  have := equiv T
  apply (tensorLeft T).map_injective
  rw [Functor.map_comp,coordinate_spec,scalar_spec,← tensor_map]
  change _ = _ ≫ (T ◁ homOfSection N s)
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]

end Arrows
end
end RationalCurves.Ambient
