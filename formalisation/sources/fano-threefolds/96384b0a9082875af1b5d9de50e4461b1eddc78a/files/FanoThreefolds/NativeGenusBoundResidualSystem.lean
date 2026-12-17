import FanoThreefolds.IntrinsicFixedDivisors
import FanoThreefolds.RecognitionGeneration

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Stacks.ProjectiveFromSections (GeneratesStalks)

universe u v
namespace FanoThreefolds.PanelE.GenusBound

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance residualTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}}

set_option maxHeartbeats 500000 in
/-- Multiplication by a Cartier section is injective. Every section
vanishing on that divisor lies in its range. -/
theorem divide_cartier
    (M H : X.Modules) [Stacks.Ample.IsInvertibleModule X M] [Stacks.Ample.IsInvertibleModule X H]
    (B : X.IdealSheafData) [effB : Stacks.Divisors.IsEffectiveCartierDivisor B]
    (e : M ⊗ Stacks.Divisors.divisorSheaf B ≅ H) :
    Function.Injective ((fixedResidualMultiply M B ≫ e.hom).app ⊤) ∧
    ∀ t : Γ(H, ⊤), zeroScheme X H t ≤ B →
      ∃ r : Γ(M, ⊤), (fixedResidualMultiply M B ≫ e.hom).app ⊤ r = t := by
  let K := Stacks.Divisors.divisorSheaf B
  let b := Stacks.Divisors.canonicalSection' B
  let Q := zeroScheme X K (b.eval (op ⊤))
  have hQ : Q = B := Stacks.Divisors.zeroScheme_canonicalSection B
  have reg := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X K b).mp
    (show Stacks.Divisors.IsEffectiveCartierDivisor Q from hQ.symm ▸ effB)
  let F := fixedResidualMultiply M B
  let G := (Scheme.Modules.pullbackPushforwardAdjunction Q.subschemeι).unit.app (M ⊗ K)
  obtain ⟨w, hw⟩ := shortExact_zeroScheme_twist_of_isRegularSection X K b reg M
  have exactS : (ShortComplex.mk F G w).ShortExact := hw
  letI : Mono F := exactS.mono_f
  have he : Function.Bijective (e.hom.app ⊤) :=
    ⟨Function.LeftInverse.injective (Scheme.Modules.app_inv_app e ⊤),
      Function.RightInverse.surjective (Scheme.Modules.app_inv_app e.symm ⊤)⟩
  refine ⟨he.injective.comp (Stacks.AlgebraicGeometry.Modules.injective_app_of_mono F ⊤), ?_⟩
  intro t ht
  obtain ⟨z,rfl⟩ := he.surjective t
  suffices h : ∃ r : Γ(M, ⊤), F.app ⊤ r = z by
    obtain ⟨r,hr⟩ := h
    exact ⟨r, congrArg (fun u => e.hom.app ⊤ u) hr⟩
  refine Stacks.AlgebraicGeometry.Modules.exists_app_eq_of_exact F G w exactS.exact ⊤ z ?_
  have hz : zeroScheme X H (e.hom.app ⊤ z) ≤ Q := ht.trans_eq hQ.symm
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 H :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry X.presheaf X.ringCatSheaf.2 H).mpr
      (recognitionDivisorInvertible X H)
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.2
      (M ⊗ Stacks.Divisors.divisorSheaf B : X.Modules) :=
    (Stacks.SheafOfModules.isInvertible_of_iso X.presheaf X.ringCatSheaf.2 e.symm).toAlgebraicGeometry
  have hz' := (zeroScheme_eq_of_iso e (rfl : e.hom.app ⊤ z = _)).le.trans hz
  change ((Scheme.Modules.pullbackPushforwardAdjunction Q.subschemeι).unit.app (M ⊗ K)).app ⊤ z = 0
  change (ConcreteCategory.hom (((Scheme.Modules.pullbackPushforwardAdjunction
    Q.subschemeι).unit.app (M ⊗ K)).app ⊤)) z = 0
  rw [← pullbackGlobalSections_eq_unit]
  apply (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X (M ⊗ K) z Q.subschemeι).mpr
  rw [factorsThrough_ideal_iff_ideal_le_ker, Q.ker_subschemeι]
  exact hz'


set_option maxHeartbeats 500000 in
/-- A subsystem whose entire base ideal is Cartier leaves a globally
generated line bundle after division. The other sections of the original
bundle need not vanish on that divisor. -/
theorem residual_family [IsIntegral X] {J : Type v}
    (M H : X.Modules) [Stacks.Ample.IsInvertibleModule X M] [Stacks.Ample.IsInvertibleModule X H]
    (B : X.IdealSheafData) [cart : Stacks.Divisors.IsEffectiveCartierDivisor B]
    (e : M ⊗ Stacks.Divisors.divisorSheaf B ≅ H)
    (t : J → Γ(H, ⊤)) (base : (⨆ i, zeroScheme X H (t i)) = B) :
    GeneratesStalks (id : Γ(M, ⊤) → Γ(M, ⊤)) := by
  let I := fixedCompleteBaseIdeal M
  have divide := (divide_cartier M H B e).2
  have contain : B ≤ B * I := by
    refine le_trans base.ge (iSup_le fun i => ?_)
    obtain ⟨r,hr⟩ := divide (t i) ((le_iSup (fun j => zeroScheme X H (t j)) i).trans_eq base)
    rw [← hr]
    by_cases z : r = 0
    · rw [z,map_zero,zeroScheme_zero]
      exact bot_le
    · rw [fixedResidual_zeroScheme_mul M H B e r z]
      exact fun U => Ideal.mul_mono_right ((le_iSup (fun a : Γ(M, ⊤) => zeroScheme X M a) r :
        zeroScheme X M r ≤ I) U)
  apply generatesStalks_of_forall_exists_mem_nonvanishingLocus
  intro x
  have outside := fixedCartier_notMem_support_of_le_mul B I cart contain x
  have notAll : ¬ ∀ a : Γ(M, ⊤), x ∈ (zeroScheme X M a).support := by
    simpa only [I, fixedCompleteBaseIdeal, Scheme.IdealSheafData.support_iSup,
      Closeds.mem_iInf] using outside
  obtain ⟨a,ha⟩ := not_forall.mp notAll
  exact ⟨a,(mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme M a x).mpr
    (fun h => ha (Scheme.IdealSheafData.mem_supportSet_iff_mem_support.mp h))⟩

/-- The residual polarization on the nose, with its comparison and
multiplication map on the actual section space. -/
theorem residual_system [IsIntegral X] {J : Type v}
    (H : X.Modules) [invH : Stacks.Ample.IsInvertibleModule X H]
    (B : X.IdealSheafData) [cart : Stacks.Divisors.IsEffectiveCartierDivisor B]
    (t : J → Γ(H, ⊤)) (base : (⨆ i, zeroScheme X H (t i)) = B) :
    ∃ M : X.Modules, Stacks.Ample.IsInvertibleModule X M ∧
      ∃ e : M ⊗ Stacks.Divisors.divisorSheaf B ≅ H,
        GeneratesStalks (id : Γ(M, ⊤) → Γ(M, ⊤)) ∧
        Function.Injective ((fixedResidualMultiply M B ≫ e.hom).app ⊤) := by
  let K := Stacks.Divisors.divisorSheaf B
  let invK := Stacks.Divisors.isInvertible_divisorSheaf B
  let m := X.picardClass H invH - X.picardClass K invK
  let M := picardRep m
  letI invM : Stacks.Ample.IsInvertibleModule X M := isInvertible_picardRep m
  have eq : X.picardClass M invM + X.picardClass K invK = X.picardClass H invH :=
    (congrArg (· + X.picardClass K invK) (picardClass_picardRep m)).trans (sub_add_cancel _ _)
  obtain ⟨e⟩ : Nonempty (M ⊗ K ≅ H) := (X.picardClass_eq_iff _ _ _ _).1
    ((Stacks.SheafOfModules.picardClass_schemeTensor X M K invM invK).trans eq)
  exact ⟨M,invM,e,residual_family M H B e t base,(divide_cartier M H B e).1⟩

end FanoThreefolds.PanelE.GenusBound
