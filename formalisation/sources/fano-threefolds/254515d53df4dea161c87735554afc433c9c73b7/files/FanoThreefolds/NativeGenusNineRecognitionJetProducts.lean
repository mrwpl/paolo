import FanoThreefolds.NativeGenusNineRecognitionMixedLeading
import FanoThreefolds.NativeGenusNineRecognitionSymmetricFrame
import FanoThreefolds.NativeGenusBoundProductLift
import FanoThreefolds.NativeGenusBoundResidualSystem

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open FanoThreefolds.PanelG.RegularCut (cutTwist equationIdeal)
open FanoThreefolds.PanelB.LinearSection (One)

universe u v w
namespace FanoThreefolds.PanelE.GenusNineRecognition
open GenusBound GenusBound.Point GenusBound.Products LowGenus Sym

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
@[instance_reducible] noncomputable local instance jetTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {m : ℕ}

namespace Leading

variable {V : Type v} [AddCommGroup V] [Module k V] {W : Type w} [AddCommGroup W] [Module k W]
  {R : Type u} [CommRing R] [Algebra k R]

/-- The first and second order parts of the given complete system.
Only products with at least one second order section will be needed. -/
structure Jets (U : Seven k →ₗ[k] V) (r : Seven k →ₗ[k] PlaneForms k 2)
    (A : V →ₗ[k] R) (I : Seven k →ₗ[k] W) (J : W →ₗ[k] V) where
  r0 : V →ₗ[k] PlaneForms k 0
  r1 : W →ₗ[k] PlaneForms k 1
  step0 : LinearMap.ker r0 = LinearMap.range J
  step1 : LinearMap.ker r1 = LinearMap.range I
  comp : ∀ x, J (I x) = U x
  read0 : R →ₗ[k] MvPolynomial (Fin 3) k
  read1 : R →ₗ[k] MvPolynomial (Fin 3) k
  read2 : R →ₗ[k] MvPolynomial (Fin 3) k
  mul0 : ∀ x y, read0 (A (U x) * A y) = (r x).val * (r0 y).val
  mul1 : ∀ x y, read1 (A (U x) * A (J y)) = (r x).val * (r1 y).val
  mul2 : ∀ x y, read2 (A (U x) * A (U y)) = (r x).val * (r y).val

private theorem tensor_mono (L M P : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] [Stacks.Ample.IsInvertibleModule X P]
    (g : L ⟶ P) (h : M ⟶ P) [Mono g] [Mono h] :
    Mono (g ⊗ₘ h) := by
  let F : X.Modules ⥤ X.Modules := tensorRight M
  let G : X.Modules ⥤ X.Modules := tensorLeft P
  letI : F.IsEquivalence := Stacks.SheafOfModules.Invertible.tensorRightFunctor_isEquivalence
    X.presheaf X.ringCatSheaf.property M
  letI : G.IsEquivalence := AlgebraicGeometry.isEquivalence_tensorLeft X P
  letI : Mono (g ▷ M) := F.map_mono g
  letI : Mono (P ◁ h) := G.map_mono h
  rw [MonoidalCategory.tensorHom_def g h]
  exact inferInstanceAs (Mono ((g ▷ M) ≫ (P ◁ h)))

theorem fixed_mono (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (D : X.IdealSheafData) [eff : IsEffectiveCartierDivisor D] :
    Mono (fixedResidualMultiply M D) := by
  let K := divisorSheaf D
  let b := Stacks.Divisors.canonicalSection' D
  let Q := zeroScheme X K (b.eval (op ⊤))
  have cut : Q = D := Stacks.Divisors.zeroScheme_canonicalSection D
  have reg := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X K b).mp
    (show IsEffectiveCartierDivisor Q from cut.symm ▸ eff)
  obtain ⟨w,hw⟩ := shortExact_zeroScheme_twist_of_isRegularSection X K b reg M
  exact hw.mono_f

theorem kernel_step [IsIntegral X] (q : X ⟶ Spec (.of k)) (j : Plane k ⟶ X)
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] (jd : j.ker = D)
    (M N : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    [Stacks.Ample.IsInvertibleModule X N] (e : M ⊗ divisorSheaf D ≅ N)
    {n : ℕ} (r : globalSectionsOverField k q N →ₗ[k] PlaneForms k n)
    (ker : ∀ x, r x = 0 ↔ recognitionRestriction q N j x = 0) (x) :
    r x = 0 ↔ ∃ v : globalSectionsOverField k q M,
      (fixedResidualMultiply M D ≫ e.hom).app ⊤ v = x := by
  rw [ker]
  constructor
  · intro h
    have zero : pullbackGlobalSections j N x = 0 :=
      (pullbackGlobalSections_eq_pullbackSectionTop j N x).trans h
    have mem := (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X N x j).mp zero
    rw [factorsThrough_ideal_iff_ideal_le_ker,jd] at mem
    exact (divide_cartier M N D e).2 x mem
  · rintro ⟨v,hv⟩
    exact (congrArg (recognitionRestriction q N j) hv.symm).trans (restriction_fixed q j D jd M N e v)

set_option maxHeartbeats 580000 in
theorem mixed_values (q : X ⟶ Spec (.of k)) (j : Plane k ⟶ X)
    (hq : j ≫ q = projToSpecCoeff k 2)
    {L M : X.Modules} {m n : ℕ}
    {e : (Scheme.Modules.pullback j).obj L ≅ twist k m}
    {f : (Scheme.Modules.pullback j).obj M ≅ twist k n}
    {U : globalSectionsOverField k q L →ₗ[k] PlaneForms k m}
    {P₂ : globalSectionsOverField k q M →ₗ[k] PlaneForms k n}
    (hu : Reads q j L m e U) (hv : Reads q j M n f P₂)
    (P : X.Modules) [Stacks.Ample.IsInvertibleModule X P]
    [Stacks.Ample.IsInvertibleModule X M]
    (g : L ⟶ P) (h : M ⟶ P) [Mono g] [Mono h]
    (A : globalSectionsOverField k q P →ₗ[k] R)
    (B : globalSectionsOverField k q (P ⊗ P) →ₗ[k] R) (ib : Function.Injective B)
    (mul : ∀ x y, B (productMap q P x y) = A x * A y) :
    ∃ S : R →ₗ[k] MvPolynomial (Fin 3) k,
      ∀ (x : globalSectionsOverField k q L) (y : globalSectionsOverField k q M),
        S (A (g.app ⊤ x) * A (h.app ⊤ y)) = (U x).val * (P₂ y).val := by
  letI : Mono (g ⊗ₘ h) := tensor_mono L M P g h
  let C : globalSectionsOverField k q (L ⊗ M) →ₗ[k] globalSectionsOverField k q (P ⊗ P) :=
    (globalSectionsOverFieldMap k q (g ⊗ₘ h)).hom
  have ic : Function.Injective C :=
    Stacks.AlgebraicGeometry.Modules.injective_app_of_mono (g ⊗ₘ h) ⊤
  let T := B.comp C
  have it : Function.Injective T := ib.comp ic
  obtain ⟨F,hF⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr it)
  obtain ⟨G,_,val⟩ := read_mixed q j hq hu hv
  refine ⟨G.comp F,fun x y => ?_⟩
  have eq : T (mix L M x y) = A (g.app ⊤ x) * A (h.app ⊤ y) := by
    rw [← mul,productMap_apply]
    exact congrArg B (Stacks.SheafOfModules.tensorSections_tensorMapAt
      X.sheaf.obj X.ringCatSheaf.property (op ⊤) L P M P g h x y)
  rw [← eq,LinearMap.comp_apply]
  exact (congrArg G (LinearMap.congr_fun hF _)).trans (val x y)

end Leading
end FanoThreefolds.PanelE.GenusNineRecognition
