import FanoThreefolds.NativeGenusTenRecognitionOrderData
import FanoThreefolds.NativeGenusTenRecognitionSpace
import FanoThreefolds.NativeGenusBoundProductLift
import FanoThreefolds.NativeGenusBoundResidualSystem

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open FanoThreefolds.PanelG.RegularCut (cutTwist equationIdeal)
open FanoThreefolds.PanelB.LinearSection (One)

universe u v w
namespace FanoThreefolds.PanelE.GenusTenRecognition
open GenusBound GenusBound.Point GenusBound.Products LowGenus Leading

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
@[instance_reducible] noncomputable local instance jetTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {m : ℕ}

namespace JetRead

variable {R : Type u} [CommRing R] [Algebra k R]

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


set_option maxHeartbeats 460000 in
private theorem pull_chart (s : Y ⟶ Spec (.of k)) (f : X ⟶ Y) [IsIso f.c]
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H]
    (A : globalSectionsOverField k s H →ₗ[k] R)
    (B : globalSectionsOverField k s (H ⊗ H) →ₗ[k] R)
    (ib : Function.Injective B) (mul : ∀ x y, B (productMap s H x y) = A x * A y) :
    let P := (Scheme.Modules.pullback f).obj H
    let q := f ≫ s
    ∃ (Q : globalSectionsOverField k s H ≃ₗ[k] globalSectionsOverField k q P)
      (C : globalSectionsOverField k q P →ₗ[k] R)
      (D : globalSectionsOverField k q (P ⊗ P) →ₗ[k] R),
      Function.Injective D ∧ (∀ x, Q x = pullbackSectionTop f H x) ∧
      (∀ x, C (Q x) = A x) ∧
      ∀ x y, D (productMap q P x y) = C x * C y := by
  intro P q
  obtain ⟨Q,T,pull,prod⟩ := Ratio.pullback_products s f H
  let C := A.comp Q.symm.toLinearMap
  let D := B.comp T.symm.toLinearMap
  have cv (x) : C (Q x) = A x := congrArg A (Q.symm_apply_apply x)
  refine ⟨Q,C,D,ib.comp T.symm.injective,pull,cv,?_⟩
  intro x y
  obtain ⟨a,rfl⟩ := Q.surjective x
  obtain ⟨b,rfl⟩ := Q.surjective y
  rw [cv,cv,← prod]
  exact (congrArg B (T.symm_apply_apply _)).trans (mul a b)

set_option maxHeartbeats 1150000 in
/-- Restrict the same three multiplication maps to the exceptional plane.
The degree-zero and degree-one kernels consist of the next fixed-factor systems. -/
theorem jet_data [IsIntegral X]
    (s : Y ⟶ Spec (.of k)) (f : X ⟶ Y) [IsIso f.c]
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H]
    (E : X.IdealSheafData) [IsEffectiveCartierDivisor E]
    (M N : X.Modules) [Stacks.Ample.IsInvertibleModule X M] [Stacks.Ample.IsInvertibleModule X N]
    (e : M ⊗ divisorSheaf E ≅ N)
    (n : N ⊗ divisorSheaf E ≅ (Scheme.Modules.pullback f).obj H)
    (j : Plane k ⟶ X) (tri : j ≫ f ≫ s = projToSpecCoeff k 2) (jd : j.ker = E)
    (ep : (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback f).obj H) ≅ twist k 0)
    {em : (Scheme.Modules.pullback j).obj M ≅ twist k 2}
    {en : (Scheme.Modules.pullback j).obj N ≅ twist k 1}
    {rm : globalSectionsOverField k (f ≫ s) M →ₗ[k] PlaneForms k 2}
    {rn : globalSectionsOverField k (f ≫ s) N →ₗ[k] PlaneForms k 1}
    (hm : Reads (f ≫ s) j M 2 em rm) (hn : Reads (f ≫ s) j N 1 en rn)
    (kn : ∀ x, rn x = 0 ↔ recognitionRestriction (f ≫ s) N j x = 0)
    (A : globalSectionsOverField k s H →ₗ[k] R)
    (B : globalSectionsOverField k s (H ⊗ H) →ₗ[k] R)
    (ib : Function.Injective B) (mul : ∀ x y, B (productMap s H x y) = A x * A y)
    (ia : Function.Injective A) (dH : Module.finrank k (globalSectionsOverField k s H) = 12)
    (dM : Module.finrank k (globalSectionsOverField k (f ≫ s) M) = 8)
    (dB : Module.finrank k (globalSectionsOverField k (f ≫ s) (M ⊗ M)) = 30)
    (om : Function.Surjective rm) :
    Nonempty (Jets (LinearMap.range A)) := by
  let P : X.Modules := (Scheme.Modules.pullback f).obj H
  let q := f ≫ s
  letI : Stacks.Ample.IsInvertibleModule X P := isInvertible_pullbackObj f H
  letI : Mono (fixedResidualMultiply M E) := fixed_mono M E
  letI : Mono (fixedResidualMultiply N E) := fixed_mono N E
  let h : N ⟶ P := fixedResidualMultiply N E ≫ n.hom
  let g : M ⟶ P := (fixedResidualMultiply M E ≫ e.hom) ≫ h
  letI : Mono h := inferInstanceAs (Mono (fixedResidualMultiply N E ≫ n.hom))
  letI : Mono g := inferInstanceAs (Mono ((fixedResidualMultiply M E ≫ e.hom) ≫ h))
  obtain ⟨Q,C,D,id',pull,cv,prod⟩ := pull_chart s f H A B ib mul
  obtain ⟨J,K,ij,_,ej,hk⟩ := Ratio.lift_products s f H N E n
  let m := fixedResidualMultiply M E ≫ e.hom
  letI : Mono m := inferInstanceAs (Mono (fixedResidualMultiply M E ≫ e.hom))
  obtain ⟨I,G,ii,_,app,hg⟩ := Ratio.mono_products q M N m
  have hval (x : globalSectionsOverField k q N) : Q (J x) = h.app ⊤ x :=
    (pull (J x)).trans (ej x)
  have hv (x : globalSectionsOverField k q N) : C (h.app ⊤ x) = A (J x) :=
    (congrArg C (hval x).symm).trans (cv (J x))
  have gv (x : globalSectionsOverField k q M) : C (g.app ⊤ x) = A (J (I x)) :=
    (congrArg (fun t : Γ(N,⊤) => C (h.app ⊤ t)) (app x).symm).trans (hv (I x))
  obtain ⟨rp,hp,kp⟩ := read_sections q j tri P 0 ep
  obtain ⟨S0,s0⟩ := mixed_values q j tri hm hp P g (𝟙 P) C D id' prod
  obtain ⟨S1,s1⟩ := mixed_values q j tri hm hn P g h C D id' prod
  obtain ⟨S2,s2⟩ := mixed_values q j tri hm hm P g g C D id' prod
  obtain ⟨SV,vv⟩ := mixed_values q j tri hp hp P (𝟙 P) (𝟙 P) C D id' prod
  obtain ⟨ST,tt⟩ := mixed_values q j tri hn hn P h h C D id' prod
  let B₂ := B.comp (K.comp G)
  have prod₂ (x y) : ∃ z, B₂ z = A (J (I x)) * A (J (I y)) := by
    refine ⟨productMap q M x y,?_⟩
    change B (K (G (productMap q M x y))) = _
    rw [hg,hk,mul]
  refine jets_of_maps A ia I ii J ij B₂ dH dM dB prod₂ (rp.comp Q.toLinearMap) rn rm
    ?_ ?_ om S0 S1 S2 ?_ ?_ ?_ SV ST ?_ ?_
  · intro x
    change rp (Q x) = 0 ↔ ∃ w, J w = x
    rw [kernel_step q j E jd N P n rp kp (Q x)]
    exact ⟨fun ⟨w,t⟩ => ⟨w,Q.injective ((hval w).trans t)⟩,
      fun ⟨w,t⟩ => ⟨w,(hval w).symm.trans (congrArg Q t)⟩⟩
  · intro x
    rw [kernel_step q j E jd M N e rn kn x]
    exact ⟨fun ⟨w,t⟩ => ⟨w,(app w).trans t⟩, fun ⟨w,t⟩ => ⟨w,(app w).symm.trans t⟩⟩
  · intro x y
    exact (congrArg S0 (congrArg₂ (· * ·) (gv x).symm (cv y).symm)).trans (s0 x (Q y))
  · intro x y
    exact (congrArg S1 (congrArg₂ (· * ·) (gv x).symm (hv y).symm)).trans (s1 x y)
  · intro x y
    exact (congrArg S2 (congrArg₂ (· * ·) (gv x).symm (gv y).symm)).trans (s2 x y)
  · intro x y
    exact (congrArg SV (congrArg₂ (· * ·) (cv x).symm (cv y).symm)).trans (vv (Q x) (Q y))
  · intro x y
    exact (congrArg ST (congrArg₂ (· * ·) (hv x).symm (hv y).symm)).trans (tt x y)

end JetRead
end FanoThreefolds.PanelE.GenusTenRecognition
