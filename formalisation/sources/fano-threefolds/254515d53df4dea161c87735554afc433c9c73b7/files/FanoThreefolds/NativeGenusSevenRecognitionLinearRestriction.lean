import FanoThreefolds.NativeGenusSevenRecognitionModel
import FanoThreefolds.PanelBLinearSubstitution
import FanoThreefolds.LowGenusImagePrimes
import FanoThreefolds.PanelEProjectedSystems
import FanoThreefolds.NativeGenusBoundRatioDimension

section LinearSystem

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE.GenusSevenRecognition

attribute [local instance] MvPolynomial.gradedAlgebra

open Opposite PanelB.LinearSection
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {k : Type u} [Field k] {X : Scheme.{u}}

set_option maxHeartbeats 850000 in
theorem linear_embedding_surjective (b : Fin 16 → polyGrading k 8 1)
    (hb : Submodule.span k (Set.range b) = ⊤) :
    Function.Surjective (pullbackSectionTop (embedding b hb)
      (twistingSheaf (polyGrading k 15) 1)) := by
  let e := twistIso (m := 15) (n := 8) b hb 1
  intro y
  obtain ⟨G,g⟩ := Stacks.ProjectiveSpace.Cohomology.surjective_degreeSection k 8 1 (e.hom.app ⊤ y)
  obtain ⟨F,f⟩ := linearPart_surjective (m := 15) (n := 8) b hb G
  refine ⟨degreeSection (polyGrading k 15) 1 F, Scheme.Modules.hom_app_injective e (op ⊤) ?_⟩
  let T := twistingSheaf (polyGrading k 15) 1
  let z := degreeSection (polyGrading k 15) 1 F
  have cmp : pullbackSectionTop (embedding b hb) T z =
      Stacks.AlgebraicGeometry.PullbackUnit.pullbackSection (embedding b hb) T z :=
    (pullbackGlobalSections_eq_pullbackSectionTop (embedding b hb) T z).symm.trans
      (Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection
        (embedding b hb) T z)
  refine (congrArg (e.hom.app ⊤) cmp).trans ?_
  exact (Stacks.AlgebraicGeometry.ProjMapTwistDegreeSection.pullbackTwistIso_degreeSection
    (substitution (m := 15) (n := 8) b)
    (Proj.irrelevant_le_map_of_surjective _ (substitution_surjective b hb))
    (substitution_surjective b hb)
    (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 16) k) 1 F).trans
      ((congrArg (degreeSection (polyGrading k 8) 1) f).trans g)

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
    (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 8)) (ci : LowGenus.CompletePolarization s i)
    (b : Fin 16 → polyGrading k 8 1) (hb : Submodule.span k (Set.range b) = ⊤)
    (L : Fin 7 → polyGrading k 15 1)
    (span : Submodule.span k (Set.range L) = LinearMap.ker (linearPart (m := 15) (n := 8) b)) :
    LinearRestriction (i ≫ embedding b hb) L := by
  refine ⟨restrict_composite i _ _ (linear_embedding_surjective b hb)
    (restrict_iso i (twistIso b hb 1).symm ci.2.2.2),?_⟩
  intro F
  change LowGenus.restrictForms (i ≫ embedding b hb) 1 F = 0 ↔ _
  rw [← LowGenus.equationIdeal_le_iff, Scheme.Hom.ker_comp, span, LinearMap.mem_ker]
  change equationIdeal 15 1 F ≤ i.ker.map (embedding b hb) ↔ _
  rw [Scheme.IdealSheafData.le_map_iff_comap_le, equation_comap]
  change PanelG.RegularCut.equationIdeal (linearPart b F) ≤ i.ker ↔ _
  rw [LowGenus.equationIdeal_le_iff]
  exact ⟨fun h => LowGenus.restrictLinear_injective i ci.2.2.1 (h.trans (map_zero _).symm),
    fun h => by rw [h,map_zero]⟩

end FanoThreefolds.PanelE.GenusSevenRecognition

end LinearSystem
