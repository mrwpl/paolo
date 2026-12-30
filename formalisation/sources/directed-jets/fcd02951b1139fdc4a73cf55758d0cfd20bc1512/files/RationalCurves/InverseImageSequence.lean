import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! Inverse image along an epimorphism in an abelian category. The
projection onto the given subobject has the same kernel as the original
map. We make no monicity assertion about the pulled-back subobject until
the relevant geometric hypothesis has been established. -/

open CategoryTheory CategoryTheory.Limits
universe v u
namespace RationalCurves.InverseImage
noncomputable section

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y V : C}
  (p : X ⟶ Y) (i : V ⟶ Y)

def radialIso :
    kernel (pullback.snd p i) ≅ kernel p :=
  let sq := (IsPullback.of_hasPullback p i).flip
  have := isIso_kernel_map_of_isPullback sq
  asIso (kernel.map _ _ _ _ sq.w)

theorem radial_commutes :
    (radialIso p i).hom ≫ kernel.ι p =
      kernel.ι (pullback.snd p i) ≫ pullback.fst p i := by
  unfold radialIso
  exact kernel.lift_ι _ _ _

theorem sequence_exact [Epi p] : (ShortComplex.kernelSequence (pullback.snd p i)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact _) inferInstance
    (show Epi (pullback.snd p i) from inferInstance)

theorem through_subobject [Mono i] {A : C} (a : A ⟶ X) :
    a ≫ p ≫ cokernel.π i = 0 ↔ ∃ b : A ⟶ pullback p i, b ≫ pullback.fst p i = a := by
  constructor
  · intro h
    have ha : (a ≫ p) ≫ cokernel.π i = 0 := by rw [Category.assoc,h]
    obtain ⟨v,hv⟩ := KernelFork.IsLimit.lift'
      (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel i)) (a ≫ p) ha
    exact ⟨pullback.lift a v hv.symm, pullback.lift_fst _ _ _⟩
  · rintro ⟨b,rfl⟩
    rw [Category.assoc, ← Category.assoc (pullback.fst _ _), pullback.condition]
    simp

end
end RationalCurves.InverseImage
