import FanoThreefolds.NativeGenusTenRecognitionPointJets
import FanoThreefolds.NativeGenusTenRecognitionPrimeDivision
import FanoThreefolds.NativeGenusTenRecognitionFormsEquiv

/-! The geometric input to the algebraic reconstruction. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom schemePullbackClass_comp)
open Stacks.ProjectiveFromSections (GeneratesStalks exists_mem_nvCover_of_generatesStalks)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Threefold.Bridges (twistOne)

universe u
namespace FanoThreefolds.PanelE.GenusTenRecognition

open GenusBound GenusBound.Flag GenusBound.Point LowGenus
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance inputTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Scheme.{u}} {n : ℕ}

open PanelB.LinearSection (One)
open Opposite

set_option maxHeartbeats 1150000 in
/-- The affine reading is faithful on the complete projective linear forms,
detects all homogeneous equations, admits primitive division in degrees
two and three, and carries the actual tangent filtration. -/
theorem marked_input [IsIntegral Y]
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim 18)
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 11)) [IsClosedImmersion i]
    (hi : CompletePolarization s i) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra k R)
      (φ : MvPolynomial (Fin 12) k →ₐ[k] R)
      (L : One k 11 →ₗ[k] R),
      Function.Injective L ∧ (∀ x, L x = φ x.val) ∧
      (∀ d (F : polyGrading k 11 d), φ F.val = 0 ↔
        F.val ∈ (i (genericPoint Y)).asHomogeneousIdeal) ∧
      Primitive (LinearMap.range L) ∧ Nonempty (Jets (LinearMap.range L)) := by
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  let H := sheafDual (canonicalBundle s)
  letI invH : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dim
  obtain ⟨e⟩ := hi.2.1
  obtain ⟨F,hF⟩ := forms_equiv s i hi H e
  have inj : Function.Injective (e.hom.app ⊤) := fun _ _ h =>
    Scheme.Modules.hom_app_injective e (op ⊤) h
  obtain ⟨R,rc,dom,alg,φ,A,B,C,ia,ib,ic,prod,mix,eval,ker⟩ :=
    Reading.cubic_values s i hi.1 H e.hom inj
  let L := A.comp F.symm.toLinearMap
  have eq : LinearMap.range L = LinearMap.range A := by
    ext x
    exact ⟨fun ⟨y,h⟩ => ⟨F.symm y,h⟩,
      fun ⟨y,h⟩ => ⟨F y,(congrArg A (F.symm_apply_apply y)).trans h⟩⟩
  refine ⟨R,rc,dom,alg,φ,L,ia.comp F.symm.injective,?_,ker,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := F.surjective x
    exact (congrArg A (F.symm_apply_apply y)).trans
      ((congrArg A (hF y)).symm.trans (eval (F y)))
  rw [eq]
  have gen := indexOneAnticanonicalGenerator s dim v.1 v.2.1 v.2.2.1
  exact ⟨Reading.primitive_values s dim H (Iso.refl H) v.1 gen A B C ib ic prod mix,
    anticanonical_jets s dim v A B ia ib prod⟩

end FanoThreefolds.PanelE.GenusTenRecognition
