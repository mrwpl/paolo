import FanoThreefolds.NativeGenusEightRecognitionAmbientComponent
import FanoThreefolds.NativeGenusEightRecognitionFormsEquiv
import FanoThreefolds.NativeGenusEightRecognitionSystemValues
import FanoThreefolds.NativeGenusEightRecognitionBasisTests
import FanoThreefolds.NativeGenusEightRecognitionTransfer

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom schemePullbackClass_comp)
open Stacks.ProjectiveFromSections (GeneratesStalks exists_mem_nvCover_of_generatesStalks)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Threefold.Bridges (twistOne)

universe u
namespace FanoThreefolds.PanelE.GenusEightRecognition

open GenusBound GenusBound.Flag GenusBound.Point LowGenus
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance recognitionCoordinatesTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Scheme.{u}} {n : ℕ}

open API20261208.GenusEight Pfaffian
open PanelB.LinearSection (One)
open PanelG.RegularCut (cutTwist)
open Opposite

namespace Slice

theorem independent_equations (b : Fin 15 → One k 9) (tests : Tests k b) :
    LinearIndependent k (equations b) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c e
  apply tests_independent b tests c
  intro l
  obtain ⟨φ,ev⟩ := linear_evaluation l
  let g := φ.toLinearMap.comp (polyGrading k 9 2).subtype
  have eq (i) : g (equations b i) = TestSlice.quadValues (l ∘ b) i := by
    have h : (fun j => φ (b j).val) = l ∘ b := funext fun j => ev (b j)
    rw [← h]
    exact values_plucker b φ i
  have r := congrArg g e
  simpa only [map_zero,map_sum,map_smul,eq,smul_eq_mul] using r

set_option maxHeartbeats 860000 in
theorem actual_equations [IsIntegral X] [IsLocallyNoetherian X]
    (s : X ⟶ Spec (.of k)) (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9))
    [IsClosedImmersion i] (ci : CompletePolarization s i)
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (e : cutTwist i 1 ≅ H)
    {R : Type u} [CommRing R] [Algebra k R]
    (A : globalSectionsOverField k s H →ₗ[k] R)
    (B : globalSectionsOverField k s (H ⊗ H) →ₗ[k] R)
    (inj : Function.Injective B) (prod : ∀ a b, B (productMap s H a b) = A a * A b)
    (a : Fin 15 → globalSectionsOverField k s H) (tests : Tests k a)
    (zero : ∀ l, TestSlice.quadValues (A ∘ a) l = 0) :
    ∃ b : Fin 15 → polyGrading k 9 1, Submodule.span k (Set.range b) = ⊤ ∧
      LinearIndependent k (equations b) ∧
      ∀ j, PanelG.RegularCut.equationIdeal (equations b j) ≤ i.ker := by
  obtain ⟨f,hf⟩ := forms_equiv s i ci H e
  let b := f ∘ a
  have tb : Tests k b := by
    intro y
    obtain ⟨r,t,h⟩ := tests y
    refine ⟨r,t,fun x v => ?_⟩
    obtain ⟨l,hl⟩ := h x v
    refine ⟨l.comp f.symm.toLinearMap,?_⟩
    rw [← hl]
    funext j
    exact congrArg l (f.symm_apply_apply (a j))
  letI : Module.Finite k (polyGrading k 9 1) :=
    Module.Finite.of_basis (PanelB.LinearSection.variableBasis k 9)
  have dim : Module.finrank k (polyGrading k 9 1) = 10 := by
    exact (Module.finrank_eq_card_basis (PanelB.LinearSection.variableBasis k 9)).trans (Fintype.card_fin 10)
  refine ⟨b,tests_span dim b tb,independent_equations b tb,?_⟩
  have ei : Function.Injective (e.hom.app ⊤) := fun _ _ h =>
    Scheme.Modules.hom_app_injective e (op ⊤) h
  obtain ⟨K,rc,dom,alg,φ,C,D,_,_,read,forms,ker⟩ := system_values s i ci.1 H e.hom ei
  have ev : (fun j => φ (b j).val) = C ∘ a := by
    funext j
    exact (forms (b j)).symm.trans (congrArg C (hf (a j)))
  intro j
  apply GenusBound.Projection.equation_of_generic i 2
  apply (ker 2 _).mp
  change φ (PanelB.LinearSection.restrictForm b (pluckerQuadrics k j)).val = 0
  rw [values_plucker,ev]
  exact Pfaffian.transfer (productMap s H) a A B inj prod zero C D read j

end Slice


end FanoThreefolds.PanelE.GenusEightRecognition
