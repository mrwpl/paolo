import FanoThreefolds.NativeGenusSixRecognitionIntrinsic
import FanoThreefolds.NativeGenusBoundQuadricComponent
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
namespace FanoThreefolds.PanelE.GenusSixRecognition

attribute [local instance] MvPolynomial.gradedAlgebra

open LowGenus GenusBound GenusBound.Projection

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- On this open the common zeros are exactly the points of the image.
Every integral family satisfying the six equations and meeting the open
lies scheme-theoretically in that image. -/
def IsolatesImage (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 7))
    (F : Fin 6 → polyGrading k 7 2) (U : (AlgebraicGeometry.Proj (polyGrading k 7)).Opens) : Prop :=
  (∀ x ∈ U, (∀ a, (F a).val ∈ x.asHomogeneousIdeal) ↔ x ∈ Set.range i) ∧
  ∀ (T : Scheme.{u}) [IsIntegral T] (f : T ⟶ AlgebraicGeometry.Proj (polyGrading k 7)),
    (∃ t : T, f t ∈ U) → (∀ a, PanelG.RegularCut.equationIdeal (F a) ≤ f.ker) → i.ker ≤ f.ker

private theorem ker_le_of_generic_image {T P : Scheme.{u}} [IsIntegral T]
    (i : X ⟶ P) (f : T ⟶ P) (hit : f (genericPoint T) ∈ Set.range i) :
    i.ker ≤ f.ker := by
  have inc : Set.range f ⊆ (i.ker.support : Set P) := by
    rintro _ ⟨t,rfl⟩
    exact ((genericPoint_specializes t).map f.continuous).mem_closed i.ker.support.isClosed
      (i.range_subset_ker_support hit)
  refine (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp (Closeds.closure_le.mpr inc)).trans ?_
  simpa only [Scheme.IdealSheafData.vanishingIdeal_top, Scheme.nilradical_eq_bot,
    Scheme.IdealSheafData.map_bot, Closeds.coe_top, Set.image_univ] using
    (Scheme.IdealSheafData.map_vanishingIdeal f (⊤ : Closeds T)).symm.le

variable [IsAlgClosed k] [CharZero k] (s : X ⟶ Spec (.of k))
    [proj : IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3)

/-- Any six independent quadrics through the complete embedding have
the homogeneous prime of the image as a minimal prime. -/
theorem quadratic_minimal_prime [IsIntegral X] (v : AtVolume s dim 10)
    (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 7)) [IsClosedImmersion i]
    (comp : CompletePolarization s i) (F : Fin 6 → polyGrading k 7 2)
    (ind : LinearIndependent k F) (eqs : ∀ a, PanelG.RegularCut.equationIdeal (F a) ≤ i.ker) :
    (i (genericPoint X)).asHomogeneousIdeal.toIdeal ∈
      (Ideal.span (Set.range fun a => (F a).val)).minimalPrimes :=
  component_of_quadrics (n := 1) s dim v i comp F ind eqs

/-- One ambient open containing the generic image point works for all
integral test schemes, in particular for the surfaces through a curve cut. -/
theorem quadratic_isolation [IsIntegral X] (v : AtVolume s dim 10)
    (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 7)) [IsClosedImmersion i]
    (comp : CompletePolarization s i) (F : Fin 6 → polyGrading k 7 2)
    (ind : LinearIndependent k F) (eqs : ∀ a, PanelG.RegularCut.equationIdeal (F a) ≤ i.ker) :
    ∃ U : (AlgebraicGeometry.Proj (polyGrading k 7)).Opens,
      i (genericPoint X) ∈ U ∧ IsolatesImage i F U := by
  obtain ⟨U,hu,only⟩ := isolate_component _ _ (quadratic_minimal_prime s dim v i comp F ind eqs)
  have test (x : AlgebraicGeometry.Proj (polyGrading k 7)) (hx : x ∈ U) :
      (∀ a, (F a).val ∈ x.asHomogeneousIdeal) ↔ x ∈ Set.range i := by
    constructor
    · intro vanish
      refine in_image_of_prime_le i x (only x hx _ x.isPrime ?_ le_rfl)
      apply Ideal.span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact vanish a
    · rintro ⟨y,rfl⟩ a
      exact mem_imagePrime_of_equation i 2 (F a) (eqs a) y
  refine ⟨U,hu,test,?_⟩
  intro T _ f meet van
  obtain ⟨t,ht⟩ := meet
  have hη : f (genericPoint T) ∈ U :=
    ((genericPoint_specializes t).map f.continuous).mem_open U.isOpen ht
  exact ker_le_of_generic_image i f ((test _ hη).mp fun a =>
    mem_imagePrime_of_equation f 2 (F a) (van a) (genericPoint T))

/-- Produce the six equations and the component open directly from the
intrinsic hypotheses. Integrality comes from the variety structure. -/
theorem intrinsic_quadratic_locus :
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A :=
      PanelG.threefoldAnticanonicalInvertible s dim
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ B : X.picardGroup, X.picardClass A a = n • B} 1 →
    anticanonicalGenus s = 6 →
    letI : IsIntegral X := proj.toIsVariety.toIsIntegral
    ∃ (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 7))
      (F : Fin 6 → polyGrading k 7 2) (U : (AlgebraicGeometry.Proj (polyGrading k 7)).Opens),
      IsClosedImmersion i ∧ CompletePolarization s i ∧
      LinearIndependent k F ∧ (∀ a, PanelG.RegularCut.equationIdeal (F a) ≤ i.ker) ∧
      ¬ LowRank 7 (i (genericPoint X)).asHomogeneousIdeal.toIdeal ∧
      i (genericPoint X) ∈ U ∧ IsolatesImage i F U := by
  refine fun ample rho index genus => ?_
  letI : IsIntegral X := proj.toIsVariety.toIsIntegral
  obtain ⟨_,_,v,i,cl,comp,F,ind,eqs⟩ := intrinsic_system s dim ample rho index genus
  letI : IsClosedImmersion i := cl
  obtain ⟨U,hu,iso⟩ := quadratic_isolation s dim v i comp F ind eqs
  exact ⟨i,F,U,cl,comp,ind,eqs,quadratic_exclusion s dim v i comp,hu,iso⟩

end FanoThreefolds.PanelE.GenusSixRecognition
