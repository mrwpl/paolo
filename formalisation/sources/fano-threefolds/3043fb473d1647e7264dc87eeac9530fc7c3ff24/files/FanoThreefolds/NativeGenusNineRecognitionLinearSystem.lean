import FanoThreefolds.NativeGenusNineRecognitionModel
import FanoThreefolds.PanelBLinearSubstitution
import FanoThreefolds.LowGenusImagePrimes
import FanoThreefolds.PanelEProjectedSystems
import FanoThreefolds.NativeGenusBoundRatioDimension

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE.GenusNineRecognition

attribute [local instance] MvPolynomial.gradedAlgebra

open Opposite PanelB.LinearSection
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
attribute [local instance] MvPolynomial.weightedGradedAlgebra

private theorem kernel_basis_fourteen_eleven {k U V : Type u} [Field k]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    (A : Module.Basis (Fin 14) k U) (C : Module.Basis (Fin 11) k V)
    (f : U →ₗ[k] V) (hf : Function.Surjective f) :
    ∃ L : Fin 3 → U, LinearIndependent k L ∧ Submodule.span k (Set.range L) = LinearMap.ker f := by
  let : Module.Finite k U := Module.Finite.of_basis A
  let : Module.Finite k V := Module.Finite.of_basis C
  have rU : Module.finrank k U = 14 := (Module.finrank_eq_card_basis A).trans (Fintype.card_fin 14)
  have rV : Module.finrank k V = 11 := (Module.finrank_eq_card_basis C).trans (Fintype.card_fin 11)
  have rank : Module.finrank k (LinearMap.ker f) = 3 := by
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
/-- The three independent equations defining the ten-plane are a basis of
the kernel on sections, and generate the ideal of the immersion. -/
theorem linear_plane (b : Fin 14 → polyGrading k 10 1)
    (hb : Submodule.span k (Set.range b) = ⊤) :
    ∃ L : Fin 3 → polyGrading k 13 1, LinearIndependent k L ∧
      Submodule.span k (Set.range L) = LinearMap.ker (linearPart (m := 13) (n := 10) b) ∧
      LinearTenPlane (embedding b hb) L := by
  have hf := linearPart_surjective (m := 13) (n := 10) b hb
  obtain ⟨L,ind,span⟩ := kernel_basis_fourteen_eleven (variableBasis k 13) (variableBasis k 10)
    (linearPart (m := 13) (n := 10) b) hf
  have hk := polynomial_kernel (m := 13) (n := 10) b hf L span
  exact ⟨L,ind,span,inferInstance,embedding_over b hb,embedding_kernel b hb L hk,⟨twistIso b hb 1⟩⟩

set_option maxHeartbeats 850000 in
theorem linear_embedding_surjective (b : Fin 14 → polyGrading k 10 1)
    (hb : Submodule.span k (Set.range b) = ⊤) :
    Function.Surjective (pullbackSectionTop (embedding b hb)
      (twistingSheaf (polyGrading k 13) 1)) := by
  let e := twistIso (m := 13) (n := 10) b hb 1
  intro y
  obtain ⟨G,g⟩ := Stacks.ProjectiveSpace.Cohomology.surjective_degreeSection k 10 1 (e.hom.app ⊤ y)
  obtain ⟨F,f⟩ := linearPart_surjective (m := 13) (n := 10) b hb G
  refine ⟨degreeSection (polyGrading k 13) 1 F, Scheme.Modules.hom_app_injective e (op ⊤) ?_⟩
  let T := twistingSheaf (polyGrading k 13) 1
  let z := degreeSection (polyGrading k 13) 1 F
  have cmp : pullbackSectionTop (embedding b hb) T z =
      Stacks.AlgebraicGeometry.PullbackUnit.pullbackSection (embedding b hb) T z :=
    (pullbackGlobalSections_eq_pullbackSectionTop (embedding b hb) T z).symm.trans
      (Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection
        (embedding b hb) T z)
  refine (congrArg (e.hom.app ⊤) cmp).trans ?_
  exact (Stacks.AlgebraicGeometry.ProjMapTwistDegreeSection.pullbackTwistIso_degreeSection
    (substitution (m := 13) (n := 10) b)
    (Proj.irrelevant_le_map_of_surjective _ (substitution_surjective b hb))
    (substitution_surjective b hb)
    (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 14) k) 1 F).trans
      ((congrArg (degreeSection (polyGrading k 10) 1) f).trans g)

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
    (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 10)) (ci : LowGenus.CompletePolarization s i)
    (b : Fin 14 → polyGrading k 10 1) (hb : Submodule.span k (Set.range b) = ⊤)
    (L : Fin 3 → polyGrading k 13 1)
    (span : Submodule.span k (Set.range L) = LinearMap.ker (linearPart (m := 13) (n := 10) b)) :
    LinearRestriction (i ≫ embedding b hb) L := by
  refine ⟨restrict_composite i _ _ (linear_embedding_surjective b hb)
    (restrict_iso i (twistIso b hb 1).symm ci.2.2.2),?_⟩
  intro F
  change LowGenus.restrictForms (i ≫ embedding b hb) 1 F = 0 ↔ _
  rw [← LowGenus.equationIdeal_le_iff, Scheme.Hom.ker_comp, span, LinearMap.mem_ker]
  change equationIdeal 13 1 F ≤ i.ker.map (embedding b hb) ↔ _
  rw [Scheme.IdealSheafData.le_map_iff_comap_le, equation_comap]
  change PanelG.RegularCut.equationIdeal (linearPart b F) ≤ i.ker ↔ _
  rw [LowGenus.equationIdeal_le_iff]
  exact ⟨fun h => LowGenus.restrictLinear_injective i ci.2.2.1 (h.trans (map_zero _).symm),
    fun h => by rw [h,map_zero]⟩

section
open LowGenus
open PanelG.RegularCut (cutTwist)
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ}
/-- A complete system identifies the original vector space with the ambient
linear forms. This applies also to the non-embedded projected system. -/
theorem forms_equiv (s : X ⟶ Spec (.of k))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    (comp : CompletePolarization s j)
    (M : X.Modules) (e : cutTwist j 1 ≅ M) :
    ∃ f : globalSectionsOverField k s M ≃ₗ[k] One k n,
      ∀ x, e.hom.app ⊤ (restrictForms j 1 (f x)) = x := by
  obtain ⟨face,_,full⟩ := comp
  subst s
  let q := j ≫ projToSpecCoeff k n
  let T := (globalSectionsOverFieldMap k q e.hom).hom
  have iso : Function.Bijective T := by
    refine ⟨fun _ _ h => Scheme.Modules.hom_app_injective e (op ⊤) h,?_⟩
    intro y
    exact ⟨e.inv.val.app (op ⊤) y,
      congrArg (fun g : M ⟶ M => g.val.app (op ⊤) y) e.inv_hom_id⟩
  have bij : Function.Bijective (restrictForms j 1) :=
    full.comp (Stacks.ProjectiveSpace.Cohomology.bijective_degreeSection (A:=k) n 1)
  let E := LinearEquiv.ofBijective (T.comp (restrictForms j 1)) (iso.comp bij)
  exact ⟨E.symm,fun x => E.apply_symm_apply x⟩



end

/-- Realize an arbitrary surjection of spaces of linear forms by a literal
coordinate substitution, with no projective change of coordinates assumed. -/
theorem realized_substitution {m n : ℕ} (r : One k m →ₗ[k] One k n)
    (onto : Function.Surjective r) :
    ∃ b : Fin (m+1) → One k n, Submodule.span k (Set.range b) = ⊤ ∧ linearPart b = r := by
  let b := r ∘ variableBasis k m
  refine ⟨b,?_,?_⟩
  · dsimp only [b]
    rw [Set.range_comp,Submodule.span_image,(variableBasis k m).span_eq,
      Submodule.map_top,LinearMap.range_eq_top.mpr onto]
  · apply (variableBasis k m).ext
    intro i
    exact (congrArg (linearPart b) (variableBasis_apply k m i)).trans (linearPart_variable b i)

theorem substitution_zero {m n d : ℕ} (b : Fin (m+1) → One k n)
    (hb : Submodule.span k (Set.range b) = ⊤) (F : polyGrading k m d)
    (h : substitution b F.val = 0) :
    PanelG.RegularCut.equationIdeal F ≤ (embedding b hb).ker := by
  let P := AlgebraicGeometry.Proj (polyGrading k n)
  have v : restrictForm b F = 0 := Subtype.ext h
  rw [← Scheme.IdealSheafData.map_bot,Scheme.IdealSheafData.le_map_iff_comap_le]
  change (equationIdeal m d F).comap (embedding b hb) ≤ ⊥
  rw [equation_comap,v]
  let T : P.Modules := twistingSheaf (polyGrading k n) (d : ℤ)
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property T :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k n) (d : ℤ)
  simp only [equationIdeal,AlgebraicGeometry.ProjectiveSpectrum.Proj.degreeSection_zero]
  exact (AlgebraicGeometry.zeroScheme_zero (X := P) T).le

end FanoThreefolds.PanelE.GenusNineRecognition
