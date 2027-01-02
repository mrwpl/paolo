import RationalCurves.RegularJetSheaf
import MiyaokaMori.AlgebraicGeometry.Cohomology.Vanishing.Stacks0b5tNoetherian
import MiyaokaMori.AlgebraicGeometry.Modules.Tensor.ModulesTensorPowCanonicalIso
import MiyaokaMori.AlgebraicGeometry.Cohomology.Basic.SheafCohomologyLinearMap
import MiyaokaMori.AlgebraicGeometry.Modules.Flat.FlatFamilyRestrictAffineBase

/-! Over the inverse image of an affine open, the relative polarization
is ample and the ordinary proper-over-an-affine Serre theorem applies.
We explicitly transport both factors of the twisted sheaf. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.RelativeSerre
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600

variable {X Y C : Scheme.{u}}

variable (F L : X.Modules) (j : Y ⟶ X) (m : ℕ)

def twistPull (M : X.Modules) (e : M ≅ tensorPow L m) :
    (Scheme.Modules.pullback j).obj (F ⊗ M) ≅
      tensor ((Scheme.Modules.pullback j).obj F)
        (tensorPow ((Scheme.Modules.pullback j).obj L) m) :=
  (Scheme.Modules.pullback j).mapIso (tensorIsoTensorObj F M).symm ≪≫
    pullbackTensorIso j F M ≪≫ tensorIsoTensorObj _ _ ≪≫
    MonoidalCategory.whiskerLeftIso _
      ((Scheme.Modules.pullback j).mapIso e ≪≫ pullbackTensorPowIso j L m) ≪≫
    (tensorIsoTensorObj _ _).symm

variable (p : X ⟶ C) [IsProper p] [IsLocallyNoetherian C] [F.IsCoherent] [L.IsLineBundle]

theorem affine_vanishing (V : C.affineOpens)
    (amp : IsAmple ((Scheme.Modules.pullback (p ⁻¹ᵁ V.1).ι).obj L)) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ M : X.Modules, (M ≅ tensorPow L m) →
      Subsingleton (Sheaf.H
        ((Scheme.Modules.pullback (p ⁻¹ᵁ V.1).ι).obj (F ⊗ M)).toAddCommGrpSheaf 1) := by
  let U := p ⁻¹ᵁ V.1
  let g : U.toScheme ⟶ Spec Γ(C,V.1) := (p ∣_ V.1) ≫ V.2.isoSpec.hom
  have : IsProper V.2.isoSpec.hom := inferInstance
  have : IsProper g := inferInstance
  have : IsNoetherianRing Γ(C,V.1) := IsLocallyNoetherian.component_noetherian V
  have := isCoherent_pullback U.ι F
  obtain ⟨N,hN⟩ :=
    sheafCohomology_tensor_pow_subsingleton_of_isAmple_of_isProper_over_noetherianRing
      g ((Scheme.Modules.pullback U.ι).obj L) amp ((Scheme.Modules.pullback U.ι).obj F)
  refine ⟨N,fun a ha M e => ?_⟩
  exact Sheaf.subsingleton_H_of_iso (hF := hN a ha 1 one_pos)
    ((SheafOfModules.toSheaf U.toScheme.ringCatSheaf).mapIso (twistPull F L U.ι a M e).symm) 1

end
end RationalCurves.RelativeSerre
