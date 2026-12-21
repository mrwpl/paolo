import FanoThreefolds.NativeGenusEightRecognitionLinearSystem
import FanoThreefolds.NativeGenusEightRecognitionIntrinsic

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE.GenusEightRecognition

attribute [local instance] MvPolynomial.gradedAlgebra

attribute [local instance] MvPolynomial.weightedGradedAlgebra
open PanelB.LinearSection API20261208.GenusEight
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- Ideal sheaf on the complete anticanonical space, with all fifteen
Plücker forms evaluated at the proposed linear coordinates. -/
noncomputable def restrictedIdeal (b : Fin 15 → polyGrading k 9 1) :
    (AlgebraicGeometry.Proj (polyGrading k 9)).IdealSheafData :=
  ⨆ i : Fin 15, equationIdeal 9 2 (restrictForm b (API20261208.GenusEight.pluckerQuadrics k i))

theorem grassmann_comap (b : Fin 15 → polyGrading k 9 1)
    (hb : Submodule.span k (Set.range b) = ⊤) :
    (grassmannIdeal k).comap (embedding b hb) = restrictedIdeal b := by
  unfold grassmannIdeal restrictedIdeal
  rw [(Scheme.IdealSheafData.map_gc (embedding b hb)).l_iSup]
  exact iSup_congr fun i => equation_comap b hb (API20261208.GenusEight.pluckerQuadrics k i)

set_option maxHeartbeats 900000 in
theorem presentation_of_spanning (s : X ⟶ Spec (.of k))
    (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) [IsClosedImmersion i]
    (ci : LowGenus.CompletePolarization s i)
    (b : Fin 15 → polyGrading k 9 1) (hb : Submodule.span k (Set.range b) = ⊤)
    (hi : i.ker = restrictedIdeal b) : Presentation s := by
  obtain ⟨L,ind,span,plane⟩ := linear_plane b hb
  have eq : (i ≫ embedding b hb).ker = grassmannIdeal k ⊔ (embedding b hb).ker := by
    rw [Scheme.Hom.ker_comp, hi, ← grassmann_comap b hb,
      Stacks.IdealSheaf.map_comap_of_isClosedImmersion]
  refine ⟨i, embedding b hb, i ≫ embedding b hb, L,
    inferInstance, ci, ind, plane, rfl, inferInstance, ?_, ?_, ?_, ?_,
    linear_restriction s i ci b hb L span⟩
  · rw [Category.assoc, plane.2.1, ci.1]
  · unfold sectionIdeal
    rw [eq, plane.2.2.1]
  · rw [Frame.immersion_kernel, eq]
  · exact ⟨((Scheme.Modules.pullbackComp i (embedding b hb)).app
        (twistingSheaf (polyGrading k 14) 1)).symm ≪≫
        (Scheme.Modules.pullback i).mapIso (twistIso b hb 1) ≪≫ ci.2.1.some⟩

theorem recognition_of_restricted_ideal
    (step : ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
      (q : Y ⟶ Spec (.of K)) [IsProjectiveVariety K q] [Smooth q]
      (d : topologicalKrullDim Y = 3), LowGenus.AtVolume q d 14 →
      ∀ i : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 9), IsClosedImmersion i →
      LowGenus.CompletePolarization q i →
      ∃ b : Fin 15 → polyGrading K 9 1, Submodule.span K (Set.range b) = ⊤ ∧
        i.ker = restrictedIdeal b) : GenusEightRecognitionStatement.{u} := by
  apply recognition_of_embedded
  intro K _ _ _ Y q _ _ d v i cl ci
  obtain ⟨b,hb,hi⟩ := step K Y q d v i cl ci
  exact presentation_of_spanning q i ci b hb hi

end FanoThreefolds.PanelE.GenusEightRecognition
