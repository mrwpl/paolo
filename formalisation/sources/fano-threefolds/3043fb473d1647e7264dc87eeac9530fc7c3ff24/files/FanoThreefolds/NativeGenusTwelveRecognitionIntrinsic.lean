import FanoThreefolds.NativeGenusTwelveRecognitionTarget
import FanoThreefolds.NativeGenusBoundEmbedding
import FanoThreefolds.NativeGenusBoundQuadricComponent

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE.GenusTwelveRecognition

attribute [local instance] MvPolynomial.gradedAlgebra

open TopologicalSpace LowGenus GenusBound GenusBound.Projection

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3)

/-- Independent quadrics cut out the generic prime of the given threefold
as a minimal prime. This holds for every choice of forty-five of them. -/
theorem quadratic_minimal_prime [IsIntegral X] (v : AtVolume s dim 22)
    (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 13)) [IsClosedImmersion i]
    (comp : CompletePolarization s i) (F : Fin 45 → polyGrading k 13 2)
    (ind : LinearIndependent k F) (eqs : ∀ a, PanelG.RegularCut.equationIdeal (F a) ≤ i.ker) :
    (i (genericPoint X)).asHomogeneousIdeal.toIdeal ∈
      (Ideal.span (Set.range fun a => (F a).val)).minimalPrimes :=
  component_of_quadrics (n := 7) s dim v i comp F ind eqs

/-- The quadratic system on the original embedded threefold contains no
nonzero relation expressible as a sum of two products of linear forms. -/
theorem quadratic_exclusion [IsIntegral X] (v : AtVolume s dim 22)
    (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 13)) (comp : CompletePolarization s i) :
    ¬ LowRank 13 (i (genericPoint X)).asHomogeneousIdeal.toIdeal :=
  no_lowRank_at_generic s dim v i comp

/-- Starting from the numerical input alone, recover the actual integral
generator, volume, complete closed immersion and forty-five quadratic equations. -/
theorem intrinsic_system :
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A :=
      PanelG.threefoldAnticanonicalInvertible s dim
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ B : X.picardGroup, X.picardClass A a = n • B} 1 →
    anticanonicalGenus s = 12 →
    Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass A a)) ∧
    Module.finrank k (globalSectionsOverField k s A) = 14 ∧ AtVolume s dim 22 ∧
    ∃ i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 13),
      IsClosedImmersion i ∧ CompletePolarization s i ∧
      ∃ F : Fin 45 → polyGrading k 13 2, LinearIndependent k F ∧
        ∀ a, PanelG.RegularCut.equationIdeal (F a) ≤ i.ker := by
  refine fun ample rho index genus => ?_
  obtain ⟨gen,_,vol,sec,_⟩ := intrinsic_numbers s dim ample rho index
  rw [genus] at sec vol
  have v : AtVolume s dim (2 * (7 : ℤ) + 8) :=
    ⟨ample,rho,index,vol.trans (by norm_num)⟩
  obtain ⟨i,cl,comp⟩ := embedded_at_volume s dim 7 v
  exact ⟨gen,by omega,v,i,cl,comp,image_quadrics (n := 7) s dim v i comp⟩

/-- It suffices to work in the complete anticanonical embedding over the
same field, with no extra hypotheses on the input of recognition. -/
theorem recognition_of_embedded
    (step : ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
      (q : Y ⟶ Spec (.of K)) [IsProjectiveVariety K q] [Smooth q]
      (d : topologicalKrullDim Y = 3), AtVolume q d 22 →
      ∀ i : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 13), IsClosedImmersion i →
      CompletePolarization q i → Presentation q) : GenusTwelveRecognitionStatement.{u} := by
  refine fun K _ _ _ Y q _ _ d ample rho index genus => ?_
  obtain ⟨_,_,v,i,cl,comp,_⟩ := intrinsic_system q d ample rho index genus
  exact step K Y q d v i cl comp

end FanoThreefolds.PanelE.GenusTwelveRecognition
