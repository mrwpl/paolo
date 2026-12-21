import FanoThreefolds.NativeGenusTenRecognitionCubicValues
import FanoThreefolds.PanelEAnticanonicalSectionCurve

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Ample (nonvanishingLocus)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open FanoThreefolds.PanelG.RegularCut (cutTwist equationIdeal)
open FanoThreefolds.PanelB.LinearSection (One)

universe u v w
namespace FanoThreefolds.PanelE.GenusTenRecognition
open GenusBound GenusBound.Point GenusBound.Products LowGenus
open Leading (mix)
open Stacks.ProjectiveFromSections (nvOpen)
namespace Reading

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
@[instance_reducible] noncomputable local instance memberDivisionTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {m : ℕ}

private theorem pull_tensor {X Y : Scheme.{u}} (j : X ⟶ Y) (L M : Y.Modules)
    (a : Γ(L, ⊤)) (b : Γ(M, ⊤)) :
    (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso j L M).hom.app ⊤
      (pullbackSectionTop j (L ⊗ M) (mix L M a b)) =
    mix ((Scheme.Modules.pullback j).obj L) ((Scheme.Modules.pullback j).obj M)
      (pullbackSectionTop j L a) (pullbackSectionTop j M b) := by
  let c := Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso j L M
  let A := (Scheme.Modules.pullback j).obj L
  let B := (Scheme.Modules.pullback j).obj M
  exact (congrArg (fun z : Γ((Scheme.Modules.pullback j).obj (L ⊗ M), ⊤) => c.hom.app ⊤ z)
      (pullbackGlobalSections_eq_pullbackSectionTop j (L ⊗ M) (mix L M a b)).symm).trans
    ((Stacks.PullbackTensorIso.pullbackGlobalSections_tensorSectionsAt j L M a b).trans
      (congrArg₂ (mix A B) (pullbackGlobalSections_eq_pullbackSectionTop j L a)
        (pullbackGlobalSections_eq_pullbackSectionTop j M b)))

/-- Compare two products after restricting to an integral divisor. The
second factor of the left side vanishes there and the other one does not. -/
private theorem factor_on_divisor [IsIntegral Y] (i : Y ⟶ X)
    (M H : X.Modules) [Stacks.Ample.IsInvertibleModule X M] [Stacks.Ample.IsInvertibleModule X H]
    (a b : Γ(M,⊤)) (s t : Γ(H,⊤)) (hs : pullbackSectionTop i H s = 0)
    (ht : pullbackSectionTop i H t ≠ 0) (eq : mix M H a s = mix M H b t) :
    pullbackSectionTop i M b = 0 := by
  let L := (Scheme.Modules.pullback i).obj M
  let N := (Scheme.Modules.pullback i).obj H
  letI : Stacks.Ample.IsInvertibleModule Y L := isInvertible_pullbackObj i M
  letI : Stacks.Ample.IsInvertibleModule Y N := isInvertible_pullbackObj i H
  let x := pullbackSectionTop i M a
  let y := pullbackSectionTop i M b
  let z := pullbackSectionTop i H s
  let w := pullbackSectionTop i H t
  have e : mix L N x z = mix L N y w := by
    refine (pull_tensor i M H a s).symm.trans ?_
    rw [eq]
    exact pull_tensor i M H b t
  have hit : nvOpen L x ⊓ nvOpen N z = nvOpen L y ⊓ nvOpen N w :=
    (Stacks.SectionProduct.nvOpen_tensorSectionsAt L N x z).symm.trans
      ((congrArg (nvOpen (Scheme.Modules.tensorObj L N)) e).trans
        (Stacks.SectionProduct.nvOpen_tensorSectionsAt L N y w))
  by_contra ny
  have hη : genericPoint Y ∈ nvOpen L y ⊓ nvOpen N w :=
    ⟨Ratio.generic_nonvanishing L y ny,Ratio.generic_nonvanishing N w ht⟩
  rw [← hit] at hη
  have bad : genericPoint Y ∈ nonvanishingLocus N z := hη.2
  rw [show z = 0 from hs,Stacks.Ample.nonvanishingLocus_zero] at bad
  exact bad

set_option maxHeartbeats 700000 in
private theorem divide_products [IsAlgClosed k] [CharZero k]
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3)
    (H : X.Modules) [inv : Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X H)
    (gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H inv)))
    (z t : globalSectionsOverField k s H) (nz : z ≠ 0) (nt : t ∉ Submodule.span k {z}) :
    (∀ a b : globalSectionsOverField k s H,
      productMap s H a z = productMap s H b t → b ∈ Submodule.span k {z}) ∧
    (∀ a b : globalSectionsOverField k s (H ⊗ H),
      mix (H ⊗ H) H a z = mix (H ⊗ H) H b t → ∃ l, productMap s H l z = b) := by
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  let p := Stacks.SheafOfModules.sectionsOfTop H z
  have val : p.eval (op ⊤) = z := Stacks.SheafOfModules.sectionsOfTop_eval_top H z
  have np := val.trans_ne nz
  let D := zeroScheme X H (p.eval (op ⊤))
  let i := D.subschemeι
  letI : IsIntegral D.subscheme := primitiveAmpleMember_isIntegral s dim H ample gen p np
  let R := recognitionRestriction s H i
  have ker : LinearMap.ker R = Submodule.span k {z} := by
    rw [← show (show globalSectionsOverField k s H from p.eval (op ⊤)) = z from val]
    exact (anticanonicalMemberKernel s dim H anti ample p np).2
  have rz : R z = 0 := LinearMap.mem_ker.mp (ker.ge (Submodule.subset_span rfl))
  have rt : R t ≠ 0 := fun h => nt (ker.le (LinearMap.mem_ker.mpr h))
  constructor
  · intro a b h
    rw [productMap_apply,productMap_apply] at h
    exact ker.le (LinearMap.mem_ker.mpr (factor_on_divisor i H H a b z t rz rt h))
  intro a b h
  let N : X.Modules := Scheme.Modules.tensorObj H H
  letI : Stacks.Ample.IsInvertibleModule X N :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule X (Scheme.Modules.tensorObj H H))
  have raw := factor_on_divisor i N H a b z t rz rt h
  obtain ⟨_, seq⟩ := shortExact_zeroScheme_twist_of_isRegularSection X H p
    (isRegularSection_of_eval_top_ne_zero H p np) H
  have unit : ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (H ⊗ H)).app ⊤ b = 0 := raw
  obtain ⟨l, hl⟩ := Stacks.Algebraization.exists_app_eq_of_shortExact _ seq ⊤ b unit
  refine ⟨l, ?_⟩
  rw [productMap_apply]
  exact (congrArg (PanelB.polarizationProduct H l) val.symm).trans
    ((PanelB.polarizationProduct_section_arrow H p l).symm.trans hl)

private theorem span_preserved {R : Type*} [CommRing R] [Algebra k R]
    {V : Type*} [AddCommGroup V] [Module k V] (A : V →ₗ[k] R) {z t : V}
    (h : t ∈ Submodule.span k {z}) : A t ∈ Submodule.span k {A z} := by
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp h
  exact Submodule.mem_span_singleton.mpr ⟨a,(map_smul A a z).symm⟩

set_option maxHeartbeats 750000 in
/-- Divisibility in the first two degrees in the affine reading of H. -/
theorem primitive_values [IsAlgClosed k] [CharZero k] {R : Type u} [CommRing R] [Algebra k R]
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3)
    (H : X.Modules) [inv : Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X H)
    (gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H inv)))
    (A : globalSectionsOverField k s H →ₗ[k] R)
    (B : globalSectionsOverField k s (H ⊗ H) →ₗ[k] R)
    (C : globalSectionsOverField k s ((H ⊗ H) ⊗ H) →ₗ[k] R)
    (ib : Function.Injective B) (ic : Function.Injective C)
    (prod : ∀ x y, B (productMap s H x y) = A x * A y)
    (mixprod : ∀ x y, C (mix (H ⊗ H) H x y) = B x * A y) :
    Primitive (LinearMap.range A) := by
  have inc := subspace_product A B (fun x y => ⟨productMap s H x y,prod x y⟩)
  constructor
  · rintro _ _ _ _ ⟨z,rfl⟩ ⟨t,rfl⟩ nz nt ⟨a,rfl⟩ ⟨b,rfl⟩ h
    apply span_preserved A
    have nd : z ≠ 0 := fun hz => nz ((congrArg A hz).trans (map_zero A))
    apply (divide_products s dim H anti ample gen z t nd (fun ht => nt (span_preserved A ht))).1 a b
    apply ib
    rw [prod,prod,mul_comm (A a),mul_comm (A b)]
    exact h
  rintro _ _ a b ⟨z,rfl⟩ ⟨t,rfl⟩ nz nt ha hb h
  obtain ⟨x,rfl⟩ := inc ha
  obtain ⟨y,rfl⟩ := inc hb
  have nd : z ≠ 0 := fun hz => nz ((congrArg A hz).trans (map_zero A))
  have e : mix (H ⊗ H) H x z = mix (H ⊗ H) H y t := by
    apply ic
    rw [mixprod,mixprod,mul_comm (B x),mul_comm (B y)]
    exact h
  obtain ⟨l,hl⟩ := (divide_products s dim H anti ample gen z t nd
    (fun ht => nt (span_preserved A ht))).2 x y e
  exact ⟨A l,LinearMap.mem_range_self A l,
    (congrArg B hl.symm).trans ((prod l z).trans (mul_comm _ _))⟩

end Reading
end FanoThreefolds.PanelE.GenusTenRecognition
