import RationalCurves.RelativeProjection
import RationalCurves.InverseImageSequence
import RationalCurves.FlatInverseImage
import MiyaokaMori.AlgebraicGeometry.Modules.LocallyFree.ModulesIsoTransport
import MiyaokaMori.AlgebraicGeometry.Modules.LocallyFree.LocallyFreeQuasicoherent
import MiyaokaMori.AlgebraicGeometry.Modules.Dual.SheafDualLocallyFree

/-! The geometric lifted subsheaf, version 13, lines 186–203. We construct
it on the smooth space and only use local freeness of V later, over U.
We identify the kernel for the actual pulled-back quotient, rather than
substituting an arbitrary abstract isomorphism of the two ambient bundles. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Tangent
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {X B S W : Scheme.{u}} (t : B ⟶ S) (s : X ⟶ S) (p : W ⟶ Limits.pullback t s)
  [Smooth s] {V : X.Modules} (i : V ⟶ fields s)

abbrev lifted := Limits.pullback (dRel t s p) ((Scheme.Modules.pullback (right t s p)).map i)

abbrev incl : lifted t s p i ⟶ fields (left t s p) :=
  pullback.fst (dRel t s p) ((Scheme.Modules.pullback (right t s p)).map i)

abbrev onto : lifted t s p i ⟶ (Scheme.Modules.pullback (right t s p)).obj V :=
  pullback.snd (dRel t s p) ((Scheme.Modules.pullback (right t s p)).map i)

theorem square : incl t s p i ≫ dRel t s p =
    onto t s p i ≫ (Scheme.Modules.pullback (right t s p)).map i := pullback.condition

theorem lifted_exact [Smooth p] :
    (ShortComplex.kernelSequence (onto t s p i)).ShortExact :=
  have := dRel_epi t s p
  InverseImage.sequence_exact _ _

def liftedVertical [Smooth p] : kernel (onto t s p i) ≅ fields p :=
  InverseImage.radialIso _ _ ≪≫ radial t s p

def quotientDifferential : fields (left t s p) ⟶
    (Scheme.Modules.pullback (right t s p)).obj (cokernel i) :=
  dRel t s p ≫ (Scheme.Modules.pullback (right t s p)).map (cokernel.π i)

theorem lifted_zero : incl t s p i ≫ quotientDifferential t s p i = 0 := by
  rw [quotientDifferential, ← Category.assoc, square, Category.assoc,
    ← Functor.map_comp, cokernel.condition, Functor.map_zero, comp_zero]

theorem fields_lf : (fields s).IsLocallyFree := by
  have := Omega_isFiniteType s
  have := isLocallyFree_omega_of_smooth s
  exact isLocallyFree_of_iso (dualSheafIsoOld (Omega s)).symm (isLocallyFree_dual' _)

variable [Smooth p] [Smooth t] [V.IsQuasicoherent] [Mono i]

theorem second_mono : Mono ((Scheme.Modules.pullback (right t s p)).map i) := by
  have := fields_lf s
  have := isQuasicoherent_of_isLocallyFree (fields s)
  exact flat_mono (right t s p) i

theorem incl_mono : Mono (incl t s p i) := by
  have := second_mono t s p i
  unfold incl
  infer_instance

def kernel_fork :
    IsLimit (KernelFork.ofι (incl t s p i) (lifted_zero t s p i)) := by
  have := second_mono t s p i
  have := incl_mono t s p i
  apply KernelFork.IsLimit.ofι'
  intro A a h
  have hk : a ≫ dRel t s p ≫ cokernel.π ((Scheme.Modules.pullback (right t s p)).map i) = 0 := by
    rw [← PreservesCokernel.π_iso_hom (Scheme.Modules.pullback (right t s p)) i,
      ← Category.assoc (dRel _ _ _), ← Category.assoc]
    unfold quotientDifferential at h
    rw [h, zero_comp]
  exact Classical.indefiniteDescription _ ((InverseImage.through_subobject _ _ a).mp hk)

def kernelIso : lifted t s p i ≅ kernel (quotientDifferential t s p i) :=
  IsLimit.conePointUniqueUpToIso (kernel_fork t s p i) (limit.isLimit _)

end
end RationalCurves.Tangent
