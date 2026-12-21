import FanoThreefolds.NativeGenusSixRecognitionTarget
import FanoThreefolds.NativeGenusBoundEmbedding
import FanoThreefolds.NativeGenusBoundImageQuadrics

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
namespace FanoThreefolds.PanelE.GenusSixRecognition

attribute [local instance] MvPolynomial.gradedAlgebra

open TopologicalSpace LowGenus GenusBound GenusBound.Projection

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3)

/-- Every complete anticanonical realization in projective seven-space
has six independent quadrics vanishing on the whole image scheme. -/
theorem six_image_quadrics (v : AtVolume s dim 10)
    (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 7)) (comp : CompletePolarization s i) :
    ∃ F : Fin 6 → polyGrading k 7 2, LinearIndependent k F ∧
      ∀ a, PanelG.RegularCut.equationIdeal (F a) ≤ i.ker :=
  image_quadrics (n := 1) s dim v i comp

/-- No nonzero quadratic equation at the generic image point is a sum
of two products of linear forms. -/
theorem quadratic_exclusion [IsIntegral X] (v : AtVolume s dim 10)
    (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 7)) (comp : CompletePolarization s i) :
    ¬ LowRank 7 (i (genericPoint X)).asHomogeneousIdeal.toIdeal :=
  no_lowRank_at_generic s dim v i comp

/-- The intrinsic genus-six hypotheses give the integral Picard generator,
eight anticanonical sections, volume ten, a complete closed immersion over
the original field and six independent quadratic equations. -/
theorem intrinsic_system :
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A :=
      PanelG.threefoldAnticanonicalInvertible s dim
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ B : X.picardGroup, X.picardClass A a = n • B} 1 →
    anticanonicalGenus s = 6 →
    Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass A a)) ∧
    Module.finrank k (globalSectionsOverField k s A) = 8 ∧ AtVolume s dim 10 ∧
    ∃ i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 7),
      IsClosedImmersion i ∧ CompletePolarization s i ∧
      ∃ F : Fin 6 → polyGrading k 7 2, LinearIndependent k F ∧
        ∀ a, PanelG.RegularCut.equationIdeal (F a) ≤ i.ker := by
  refine fun ample rho index genus => ?_
  obtain ⟨gen,_,vol,sec,_⟩ := intrinsic_numbers s dim ample rho index
  rw [genus] at sec vol
  have v : AtVolume s dim (2 * (1 : ℤ) + 8) :=
    ⟨ample,rho,index,vol.trans (by norm_num)⟩
  obtain ⟨i,cl,comp⟩ := embedded_at_volume s dim 1 v
  exact ⟨gen,by omega,v,i,cl,comp,six_image_quadrics s dim v i comp⟩

/-- Reduce the intrinsic target to recognizing a complete embedding of
the original polarized variety. -/
theorem recognition_of_embedded
    (step : ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
      (q : Y ⟶ Spec (.of K)) [IsProjectiveVariety K q] [Smooth q]
      (d : topologicalKrullDim Y = 3), AtVolume q d 10 →
      ∀ i : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 7), IsClosedImmersion i →
      CompletePolarization q i → Presentation q) : GenusSixRecognitionStatement.{u} := by
  refine fun K _ _ _ Y q _ _ d ample rho index genus => ?_
  obtain ⟨_,_,v,i,cl,comp,_⟩ := intrinsic_system q d ample rho index genus
  exact step K Y q d v i cl comp

end FanoThreefolds.PanelE.GenusSixRecognition
