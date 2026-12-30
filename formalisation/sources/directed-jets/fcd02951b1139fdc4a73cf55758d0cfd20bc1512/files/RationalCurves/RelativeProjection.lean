import RationalCurves.TangentDifferential
import MiyaokaMori.AlgebraicGeometry.Modules.Differentials.OmegaPullbackMap

/-! Relative differential of the second projection from a smooth space
over a product. The composite on forms goes through the actual pullback
of differentials in the cartesian square. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Tangent
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {X B S W : Scheme.{u}} (t : B ⟶ S) (s : X ⟶ S) (p : W ⟶ Limits.pullback t s)

abbrev left := p ≫ pullback.fst t s
abbrev right := p ≫ pullback.snd t s

def squareForms :
    (Scheme.Modules.pullback (pullback.snd t s)).obj (Omega s) ≅ Omega (pullback.fst t s) :=
  let h := (IsPullback.of_hasPullback t s).flip
  have := Omega.pullbackMap_isIso_of_isPullback _ _ _ _ h
  asIso (Omega.pullbackMap _ _ _ _ h.w)

def productForms :
    (Scheme.Modules.pullback (right t s p)).obj (Omega s) ≅
      (Scheme.Modules.pullback p).obj (Omega (pullback.fst t s)) :=
  ((Scheme.Modules.pullbackComp p (pullback.snd t s)).app (Omega s)).symm ≪≫
    (Scheme.Modules.pullback p).mapIso (squareForms t s)

def differential : (Scheme.Modules.pullback (right t s p)).obj (Omega s) ⟶
    Omega (left t s p) :=
  (productForms t s p).hom ≫ Omega.baseChangeMap p (pullback.fst t s)

variable [Smooth s]

def targetIso : dualSheaf ((Scheme.Modules.pullback p).obj (Omega (pullback.fst t s))) ≅
    (Scheme.Modules.pullback (right t s p)).obj (fields s) :=
  have := Omega_isFiniteType s
  have := isLocallyFree_omega_of_smooth s
  (dualSheafFunctor W).mapIso (productForms t s p).op ≪≫
    (dualPull (right t s p) (Omega s)).symm

def dRel : fields (left t s p) ⟶ (Scheme.Modules.pullback (right t s p)).obj (fields s) :=
  onPulledForms p (pullback.fst t s) ≫ (targetIso t s p).hom

theorem dRel_comp :
    letI := Omega_isFiniteType s
    letI := isLocallyFree_omega_of_smooth s
    dRel t s p ≫ (dualPull (right t s p) (Omega s)).hom =
      dualSheafMap (differential t s p) := by
  have := Omega_isFiniteType s
  have := isLocallyFree_omega_of_smooth s
  unfold dRel targetIso
  rw [Category.assoc, Iso.trans_hom, Category.assoc, Iso.symm_hom,
    Iso.inv_hom_id, Category.comp_id]
  exact ((dualSheafFunctor W).map_comp
    (Omega.baseChangeMap p (pullback.fst t s)).op (productForms t s p).hom.op).symm

theorem dRel_epi [Smooth p] : Epi (dRel t s p) :=
  have := onPulledForms_epi p (pullback.fst t s)
  inferInstanceAs (Epi (onPulledForms p (pullback.fst t s) ≫ (targetIso t s p).hom))

def radial [Smooth p] : kernel (dRel t s p) ≅ fields p :=
  kernelCompMono (onPulledForms p (pullback.fst t s)) (targetIso t s p).hom ≪≫
    verticalIso p (pullback.fst t s)

end
end RationalCurves.Tangent
