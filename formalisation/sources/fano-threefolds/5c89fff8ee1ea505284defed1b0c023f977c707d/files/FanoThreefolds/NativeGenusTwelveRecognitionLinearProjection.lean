import FanoThreefolds.NativeGenusTwelveRecognitionRelationRank
import FanoThreefolds.PanelBLinearSubstitution
import FanoThreefolds.LowGenusImagePrimes
import FanoThreefolds.PanelEProjectedSystems
import FanoThreefolds.NativeGenusBoundRatioDimension

section LinearSystem

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE.GenusTwelveRecognition

attribute [local instance] MvPolynomial.gradedAlgebra

open GenusTwelve (orderedDimension)
open Opposite PanelB.LinearSection
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
attribute [local instance] MvPolynomial.weightedGradedAlgebra

private theorem kernel_basis_ordered {k U V : Type u} [Field k]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    (A : Module.Basis (Fin (orderedDimension+1)) k U) (C : Module.Basis (Fin 14) k V)
    (f : U →ₗ[k] V) (hf : Function.Surjective f) :
    ∃ L : Fin 196 → U, LinearIndependent k L ∧ Submodule.span k (Set.range L) = LinearMap.ker f := by
  let : Module.Finite k U := Module.Finite.of_basis A
  let : Module.Finite k V := Module.Finite.of_basis C
  have rU : Module.finrank k U = 210 :=
    (Module.finrank_eq_card_basis A).trans ((Fintype.card_fin _).trans Ordered.card_variables)
  have rV : Module.finrank k V = 14 := (Module.finrank_eq_card_basis C).trans (Fintype.card_fin 14)
  have rank : Module.finrank k (LinearMap.ker f) = 196 := by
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
/-- The independent equations defining the thirteen-plane are a basis of
the kernel on sections, and generate the ideal of the immersion. -/
theorem linear_plane (b : Fin (orderedDimension+1) → polyGrading k 13 1)
    (hb : Submodule.span k (Set.range b) = ⊤) :
    ∃ L : Fin 196 → polyGrading k orderedDimension 1, LinearIndependent k L ∧
      Submodule.span k (Set.range L) = LinearMap.ker (linearPart (m := orderedDimension) (n := 13) b) ∧
      LinearThirteenPlane (embedding b hb) L := by
  have hf := linearPart_surjective (m := orderedDimension) (n := 13) b hb
  obtain ⟨L,ind,span⟩ := kernel_basis_ordered (variableBasis k orderedDimension) (variableBasis k 13)
    (linearPart (m := orderedDimension) (n := 13) b) hf
  have hk := polynomial_kernel (m := orderedDimension) (n := 13) b hf L span
  exact ⟨L,ind,span,inferInstance,embedding_over b hb,embedding_kernel b hb L hk,⟨twistIso b hb 1⟩⟩

set_option maxHeartbeats 850000 in
theorem linear_embedding_surjective (b : Fin (orderedDimension+1) → polyGrading k 13 1)
    (hb : Submodule.span k (Set.range b) = ⊤) :
    Function.Surjective (pullbackSectionTop (embedding b hb)
      (twistingSheaf (polyGrading k orderedDimension) 1)) := by
  let e := twistIso (m := orderedDimension) (n := 13) b hb 1
  intro y
  obtain ⟨G,g⟩ := Stacks.ProjectiveSpace.Cohomology.surjective_degreeSection k 13 1 (e.hom.app ⊤ y)
  obtain ⟨F,f⟩ := linearPart_surjective (m := orderedDimension) (n := 13) b hb G
  refine ⟨degreeSection (polyGrading k orderedDimension) 1 F, Scheme.Modules.hom_app_injective e (op ⊤) ?_⟩
  let T := twistingSheaf (polyGrading k orderedDimension) 1
  let z := degreeSection (polyGrading k orderedDimension) 1 F
  have cmp : pullbackSectionTop (embedding b hb) T z =
      Stacks.AlgebraicGeometry.PullbackUnit.pullbackSection (embedding b hb) T z :=
    (pullbackGlobalSections_eq_pullbackSectionTop (embedding b hb) T z).symm.trans
      (Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection
        (embedding b hb) T z)
  refine (congrArg (e.hom.app ⊤) cmp).trans ?_
  exact (Stacks.AlgebraicGeometry.ProjMapTwistDegreeSection.pullbackTwistIso_degreeSection
    (substitution (m := orderedDimension) (n := 13) b)
    (Proj.irrelevant_le_map_of_surjective _ (substitution_surjective b hb))
    (substitution_surjective b hb)
    (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (orderedDimension+1)) k) 1 F).trans
      ((congrArg (degreeSection (polyGrading k 13) 1) f).trans g)

private theorem restrict_iso {Y : Scheme.{u}} (i : X ⟶ Y)
    {L N : Y.Modules} (e : L ≅ N) (full : Function.Surjective (pullbackSectionTop i L)) :
    Function.Surjective (pullbackSectionTop i N) := by
  let p := (Scheme.Modules.pullback i).mapIso e
  intro t
  obtain ⟨a,ha⟩ := full (p.inv.app ⊤ t)
  exact ⟨e.hom.app ⊤ a, (pullbackSectionTop_naturality i e.hom a).symm.trans
    ((congrArg (p.hom.app ⊤) ha).trans (Scheme.Modules.app_inv_app p.symm ⊤ t))⟩

private theorem restrict_composite {Y Z : Scheme.{u}} (i : X ⟶ Y) (j : Y ⟶ Z) (H : Z.Modules)
    (full : Function.Surjective (pullbackSectionTop j H))
    (onto : Function.Surjective (pullbackSectionTop i ((Scheme.Modules.pullback j).obj H))) :
    Function.Surjective (pullbackSectionTop (i ≫ j) H) := by
  let e := (Scheme.Modules.pullbackComp i j).app H
  intro y
  obtain ⟨a,ha⟩ := onto (e.inv.app ⊤ y)
  obtain ⟨b,hb⟩ := full a
  exact ⟨b,Scheme.Modules.inv_app_injective e (op ⊤)
    ((pullbackSectionTop_comp i j H b).trans ((congrArg (pullbackSectionTop i _) hb).trans ha))⟩

set_option maxHeartbeats 850000 in
theorem linear_restriction (s : X ⟶ Spec (.of k))
    (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 13)) (ci : LowGenus.CompletePolarization s i)
    (b : Fin (orderedDimension+1) → polyGrading k 13 1) (hb : Submodule.span k (Set.range b) = ⊤)
    (B : GenusTwelve.Net k)
    (span : linearRelations B = LinearMap.ker (linearPart (m := orderedDimension) (n := 13) b)) :
    LinearRestriction (i ≫ embedding b hb) B := by
  refine ⟨restrict_composite i _ _ (linear_embedding_surjective b hb)
    (restrict_iso i (twistIso b hb 1).symm ci.2.2.2),?_⟩
  intro F
  change LowGenus.restrictForms (i ≫ embedding b hb) 1 F = 0 ↔ _
  rw [← LowGenus.equationIdeal_le_iff, Scheme.Hom.ker_comp, span, LinearMap.mem_ker]
  change equationIdeal orderedDimension 1 F ≤ i.ker.map (embedding b hb) ↔ _
  rw [Scheme.IdealSheafData.le_map_iff_comap_le, equation_comap]
  change PanelG.RegularCut.equationIdeal (linearPart b F) ≤ i.ker ↔ _
  rw [LowGenus.equationIdeal_le_iff]
  exact ⟨fun h => LowGenus.restrictLinear_injective i ci.2.2.1 (h.trans (map_zero _).symm),
    fun h => by rw [h,map_zero]⟩

end FanoThreefolds.PanelE.GenusTwelveRecognition

end LinearSystem
