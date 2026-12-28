import RationalCurves.DualEmbedding
import MiyaokaMori.AlgebraicGeometry.Modules.OmegaFiniteType
import MiyaokaMori.AlgebraicGeometry.Modules.Differentials.RelativeDifferentialsLocallyFree
import MiyaokaMori.AlgebraicGeometry.Modules.Dual.DualPullbackCommute
import MiyaokaMori.AlgebraicGeometry.Modules.Dual.DualShortExactLocallyFree
import MiyaokaMori.AlgebraicGeometry.Morphisms.Stacks02k4

/-! The dual of the fundamental sequence with the actual differential.
We keep its map on forms visible so that the subbundle in the inverse
image construction is pulled back along the specified projection. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open MiyaokaMori.DualPullback
universe u
namespace RationalCurves.Tangent
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {X Y S : Scheme.{u}} (p : X ⟶ Y) (q : Y ⟶ S)

abbrev fields {X Y : Scheme.{u}} (p : X ⟶ Y) := dualSheaf (Omega p)

def vertical : fields p ⟶ fields (p ≫ q) := dualSheafMap (Omega.compMap p q)

def onPulledForms : fields (p ≫ q) ⟶ dualSheaf ((Scheme.Modules.pullback p).obj (Omega q)) :=
  dualSheafMap (Omega.baseChangeMap p q)

attribute [local instance] dualSheafFunctor_additive

def sequence := (ShortComplex.mk _ _ (Omega.baseChangeMap_comp_compMap p q)).op.map
  (dualSheafFunctor X)

theorem sequence_exact [Smooth p] : (sequence p q).ShortExact := by
  let S := ShortComplex.mk _ _ (Omega.baseChangeMap_comp_compMap p q)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' (Omega.baseChangeMap_compMap_exact p q)
    (Omega.baseChangeMap_mono p q) (Omega.compMap_epi p q)
  have : S.X₃.IsLocallyFree := isLocallyFree_omega_of_smooth p
  have : S.X₃.IsFiniteType := Omega_isFiniteType p
  exact dualSheafFunctor_shortExact hS

theorem onPulledForms_epi [Smooth p] : Epi (onPulledForms p q) :=
  (sequence_exact p q).epi_g

def verticalIso [Smooth p] : kernel (onPulledForms p q) ≅ fields p :=
  have h := sequence_exact p q
  have : Mono (sequence p q).f := h.mono_f
  IsLimit.conePointUniqueUpToIso (kernelIsKernel (sequence p q).g) h.exact.fIsKernel

def dualPull (F : Y.Modules) [F.IsLocallyFree] [F.IsFiniteType] :
    (Scheme.Modules.pullback p).obj (dualSheaf F) ≅ dualSheaf ((Scheme.Modules.pullback p).obj F) :=
  have := Psi_isIso p F
  (Scheme.Modules.pullback p).mapIso (dualSheafIsoOld F) ≪≫ asIso (Psi p F) ≪≫
    (dualSheafIsoOld _).symm

end
end RationalCurves.Tangent
