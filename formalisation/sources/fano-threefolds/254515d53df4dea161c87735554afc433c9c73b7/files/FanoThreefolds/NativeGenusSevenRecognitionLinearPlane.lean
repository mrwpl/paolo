import FanoThreefolds.NativeGenusSevenRecognitionModel
import FanoThreefolds.PanelBLinearSubstitution

section LinearSystem

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE.GenusSevenRecognition

attribute [local instance] MvPolynomial.gradedAlgebra

open Opposite PanelB.LinearSection
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
attribute [local instance] MvPolynomial.weightedGradedAlgebra

private theorem kernel_basis_sixteen_nine {k U V : Type u} [Field k]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    (A : Module.Basis (Fin 16) k U) (C : Module.Basis (Fin 9) k V)
    (f : U →ₗ[k] V) (hf : Function.Surjective f) :
    ∃ L : Fin 7 → U, LinearIndependent k L ∧ Submodule.span k (Set.range L) = LinearMap.ker f := by
  let : Module.Finite k U := Module.Finite.of_basis A
  let : Module.Finite k V := Module.Finite.of_basis C
  have rU : Module.finrank k U = 16 := (Module.finrank_eq_card_basis A).trans (Fintype.card_fin 16)
  have rV : Module.finrank k V = 9 := (Module.finrank_eq_card_basis C).trans (Fintype.card_fin 9)
  have rank : Module.finrank k (LinearMap.ker f) = 7 := by
    have h := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hf, finrank_top, rV, rU] at h
    omega
  let : Module.Free k (LinearMap.ker f) := Module.Free.of_divisionRing k (LinearMap.ker f)
  let : Module.Finite k (LinearMap.ker f) := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank k (LinearMap.ker f))
  let B := Module.finBasisOfFinrankEq k (LinearMap.ker f) rank
  let L := fun i => ((B i).val : U)
  have span : Submodule.span k (Set.range L) = LinearMap.ker f := by
    change Submodule.span k (Set.range ((LinearMap.ker f).subtype ∘ B)) = LinearMap.ker f
    rw [Set.range_comp, Submodule.span_image, B.span_eq, Submodule.map_subtype_top]
  exact ⟨L, B.linearIndependent.map' (LinearMap.ker f).subtype (Submodule.ker_subtype _), span⟩

variable {k : Type u} [Field k] {X : Scheme.{u}}

set_option maxHeartbeats 650000 in
/-- The seven independent equations defining the eight-plane are a basis of
the kernel on sections, and generate the ideal of the immersion. -/
theorem linear_plane (b : Fin 16 → polyGrading k 8 1)
    (hb : Submodule.span k (Set.range b) = ⊤) :
    ∃ L : Fin 7 → polyGrading k 15 1, LinearIndependent k L ∧
      Submodule.span k (Set.range L) = LinearMap.ker (linearPart (m := 15) (n := 8) b) ∧
      LinearEightPlane (embedding b hb) L := by
  have hf := linearPart_surjective (m := 15) (n := 8) b hb
  obtain ⟨L,ind,span⟩ := kernel_basis_sixteen_nine (variableBasis k 15) (variableBasis k 8)
    (linearPart (m := 15) (n := 8) b) hf
  have hk := polynomial_kernel (m := 15) (n := 8) b hf L span
  exact ⟨L,ind,span,inferInstance,embedding_over b hb,embedding_kernel b hb L hk,⟨twistIso b hb 1⟩⟩

end FanoThreefolds.PanelE.GenusSevenRecognition

end LinearSystem
