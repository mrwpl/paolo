import FanoThreefolds.NativeGenusBoundResidualRank
import StacksFrontier.AlgebraicGeometry.Divisors.TensorPower
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequenceTwist

/-! A common Cartier factor on a modification can be restored in both
the linear system and its square, preserving all products and their rank. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf)
open FanoThreefolds.PanelB (polarizationProduct)

universe u v
namespace FanoThreefolds.PanelE.GenusBound.Ratio
open Point

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance ratioTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

private theorem square_mono (M N : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    [Stacks.Ample.IsInvertibleModule X N] (g : M ⟶ N) [Mono g] :
    Mono (g ⊗ₘ g) := by
  let F : X.Modules ⥤ X.Modules := tensorRight M
  let G : X.Modules ⥤ X.Modules := tensorLeft N
  letI : F.IsEquivalence := Stacks.SheafOfModules.Invertible.tensorRightFunctor_isEquivalence
    X.presheaf X.ringCatSheaf.property M
  letI : G.IsEquivalence := AlgebraicGeometry.isEquivalence_tensorLeft X N
  letI : Mono (g ▷ M) := F.map_mono g
  letI : Mono (N ◁ g) := G.map_mono g
  rw [MonoidalCategory.tensorHom_def g g]
  exact inferInstanceAs (Mono ((g ▷ M) ≫ (N ◁ g)))

private theorem common_mono (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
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

/-- Send sections and their products through an inclusion of two
invertible modules, keeping injectivity on the entire tensor square. -/
theorem mono_products (q : X ⟶ Spec (.of k)) (M N : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] [Stacks.Ample.IsInvertibleModule X N]
    (g : M ⟶ N) [Mono g] :
    ∃ R : globalSectionsOverField k q M →ₗ[k] globalSectionsOverField k q N,
    ∃ T : globalSectionsOverField k q (M ⊗ M) →ₗ[k] globalSectionsOverField k q (N ⊗ N),
      Function.Injective R ∧ Function.Injective T ∧
      (∀ x, R x = g.app ⊤ x) ∧
      ∀ x y, T (productMap q M x y) = productMap q N (R x) (R y) := by
  letI : Mono (g ⊗ₘ g) := square_mono M N g
  let R := (globalSectionsOverFieldMap k q g).hom
  let T := (globalSectionsOverFieldMap k q (g ⊗ₘ g)).hom
  refine ⟨R,T,Stacks.AlgebraicGeometry.Modules.injective_app_of_mono g ⊤,
    Stacks.AlgebraicGeometry.Modules.injective_app_of_mono (g ⊗ₘ g) ⊤,fun _ => rfl,?_⟩
  intro x y
  rw [productMap_apply,productMap_apply]
  exact Stacks.SheafOfModules.tensorSections_tensorMapAt X.sheaf.obj X.ringCatSheaf.property
    (op ⊤) M N M N g g x y

private theorem map_bijective (s : X ⟶ Spec (.of k)) {M N : X.Modules} (e : M ≅ N) :
    Function.Bijective (globalSectionsOverFieldMap k s e.hom).hom := by
  refine ⟨fun _ _ h => Scheme.Modules.hom_app_injective e (op ⊤) h,?_⟩
  intro y
  exact ⟨e.inv.val.app (op ⊤) y,
    congrArg (fun g : N ⟶ N => g.val.app (op ⊤) y) e.inv_hom_id⟩

set_option maxHeartbeats 450000 in
/-- The linear and square systems pull back by bijections when the
structure sheaf has its original direct image. -/
theorem pullback_products (s : Y ⟶ Spec (.of k)) (f : X ⟶ Y) [IsIso f.c]
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H] :
    let G := (Scheme.Modules.pullback f).obj H
    letI := isInvertible_pullbackObj f H
    ∃ E : globalSectionsOverField k s H ≃ₗ[k] globalSectionsOverField k (f ≫ s) G,
    ∃ F : globalSectionsOverField k s (H ⊗ H) ≃ₗ[k] globalSectionsOverField k (f ≫ s) (G ⊗ G),
      (∀ x, E x = pullbackSectionTop f H x) ∧
      ∀ x y, F (productMap s H x y) = productMap (f ≫ s) G (E x) (E y) := by
  let G := (Scheme.Modules.pullback f).obj H
  letI : Stacks.Ample.IsInvertibleModule X G := isInvertible_pullbackObj f H
  let L : Y.Modules := Scheme.Modules.tensorObj H H
  letI : Stacks.Ample.IsInvertibleModule Y L :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule Y (Scheme.Modules.tensorObj H H))
  let c := Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso f H H
  let B := recognitionRestriction s H f
  let C := recognitionRestriction s L f
  have hb : Function.Bijective B := Scheme.Modules.bijective_pullbackGlobalSection_of_isIso_c f H
  have hc : Function.Bijective C := Scheme.Modules.bijective_pullbackGlobalSection_of_isIso_c f L
  let E := LinearEquiv.ofBijective B hb
  let F := LinearEquiv.ofBijective ((globalSectionsOverFieldMap k (f ≫ s) c.hom).hom.comp C)
    ((map_bijective (f ≫ s) c).comp hc)
  refine ⟨E,F,fun _ => rfl,?_⟩
  intro x y
  rw [productMap_apply,productMap_apply]
  exact PanelB.polarizationProduct_pullbackSectionTop f H x y

set_option maxHeartbeats 450000 in
theorem lift_products (s : Y ⟶ Spec (.of k)) (f : X ⟶ Y) [IsIso f.c]
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H]
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (e : M ⊗ divisorSheaf D ≅ (Scheme.Modules.pullback f).obj H) :
    ∃ R : globalSectionsOverField k (f ≫ s) M →ₗ[k] globalSectionsOverField k s H,
    ∃ T : globalSectionsOverField k (f ≫ s) (M ⊗ M) →ₗ[k] globalSectionsOverField k s (H ⊗ H),
      Function.Injective R ∧ Function.Injective T ∧
      (∀ x, pullbackSectionTop f H (R x) = (fixedResidualMultiply M D ≫ e.hom).app ⊤ x) ∧
      ∀ x y, T (productMap (f ≫ s) M x y) = productMap s H (R x) (R y) := by
  let G := (Scheme.Modules.pullback f).obj H
  letI : Stacks.Ample.IsInvertibleModule X G := isInvertible_pullbackObj f H
  let g := fixedResidualMultiply M D ≫ e.hom
  letI : Mono (fixedResidualMultiply M D) := common_mono M D
  letI : Mono g := inferInstanceAs (Mono (fixedResidualMultiply M D ≫ e.hom))
  obtain ⟨P,Q,ip,iq,acts,prod⟩ := mono_products (f ≫ s) M G g
  obtain ⟨E,F,ev,mul⟩ := pullback_products s f H
  let R := E.symm.toLinearMap.comp P
  let T := F.symm.toLinearMap.comp Q
  have face (x) : E (R x) = P x := E.apply_symm_apply _
  refine ⟨R,T,E.symm.injective.comp ip,F.symm.injective.comp iq,
    fun x => (ev (R x)).symm.trans ((face x).trans (acts x)),?_⟩
  intro x y
  apply F.injective
  have first : F (T (productMap (f ≫ s) M x y)) = Q (productMap (f ≫ s) M x y) :=
    F.apply_symm_apply _
  rw [first,prod,mul,face,face]

end FanoThreefolds.PanelE.GenusBound.Ratio
