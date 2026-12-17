import StacksFrontier.AlgebraicGeometry.ConormalAlgebra.Pieces
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeFactorization
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeBaseChange.PullbackSections
import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.Ratio

/-! A first normal derivative is restriction of a section of the
twisted ideal. If it vanishes at a point then the local equation
belongs to the square of the point ideal. -/

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.ProjectiveFromSections (resT nvOpen div_smul)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Ratio

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

variable {X C S : Scheme.{u}} {A M : X.Modules} {U : X.Opens}

/-- Read a section in the basis given by a nonvanishing section. -/
def readBasis [Stacks.Ample.IsInvertibleModule X M] (s : Γ(M,⊤)) (h : U ≤ nvOpen M s) :
    Γ(M,U) ≃ₗ[Γ(X,U)] Γ(X,U) :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton Γ(X,U) Γ(M,U) (resT U s))
    (Stacks.NonvanishingSpelling.bijective_smul X M s h)).symm

theorem readBasis_apply [Stacks.Ample.IsInvertibleModule X M] (s : Γ(M,⊤))
    (h : U ≤ nvOpen M s) (a : Γ(M,U)) :
    readBasis s h a = Stacks.ProjectiveFromSections.div s h a := by
  apply (readBasis s h).symm.injective
  exact ((readBasis s h).symm_apply_apply a).trans (div_smul s h a).symm

private theorem pullback_local_zero (i : C ⟶ X) (p : S ⟶ C) (α : A ⟶ M)
    (kill : α ≫ (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M = 0)
    (inside : ⊤ ≤ (p ≫ i) ⁻¹ᵁ U) (a : Γ(A,U)) :
    Scheme.Modules.pullbackSection (p ≫ i) M U ⊤ inside (α.app U a) = 0 := by
  have vanished : ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M).val.app
      (op U) (α.app U a) = 0 :=
    congrArg (fun f : A ⟶ (Scheme.Modules.pushforward i).obj
      ((Scheme.Modules.pullback i).obj M) => f.app U a) kill
  have first : Scheme.Modules.pullbackSection i M U (i ⁻¹ᵁ U) le_rfl (α.app U a) = 0 := by
    unfold Scheme.Modules.pullbackSection
    rw [vanished]
    exact map_zero (((Scheme.Modules.pullback i).obj M).val.map
      (homOfLE (le_rfl : i ⁻¹ᵁ U ≤ i ⁻¹ᵁ U)).op).hom
  have again : Scheme.Modules.pullbackSection p ((Scheme.Modules.pullback i).obj M)
      (i ⁻¹ᵁ U) ⊤ inside 0 = 0 := by
    unfold Scheme.Modules.pullbackSection
    rw [map_zero]
    exact map_zero (((Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback i).obj M)).val.map
      (homOfLE inside).op).hom
  rw [← Scheme.Modules.pullbackSection_comp p i M U (i ⁻¹ᵁ U) ⊤ le_rfl inside inside,first]
  rw [again]
  exact map_zero (((Scheme.Modules.pullbackComp p i).hom.app M).val.app (op ⊤)).hom

private theorem double_zero {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    (m : Ideal R) (f : E →ₗ[R] R) (zero : ∀ x, f x ∈ m) (a : E)
    (van : a ∈ m • (⊤ : Submodule R E)) : f a ∈ m ^ 2 := by
  rw [pow_two]
  refine Submodule.smul_induction_on (p := fun t => f t ∈ m * m) van
    (fun r hr x _ => ?_) (fun b c hb hc => ?_)
  · rw [map_smul,smul_eq_mul]
    exact Ideal.mul_mem_mul hr (zero x)
  · rw [map_add]
    exact Ideal.add_mem _ hb hc

/-- Evaluate a twisted ideal section first on the curve and then at
a point. Only the zero composite with the restriction map is required
of the inclusion, so the lemma applies directly to an exact sequence. -/
theorem normalDerivative_zero [A.IsQuasicoherent] [M.IsQuasicoherent]
    (i : C ⟶ X) (p : S ⟶ C) [IsAffine S] (α : A ⟶ M)
    (kill : α ≫ (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M = 0)
    (hU : IsAffineOpen U) (inside : ⊤ ≤ (p ≫ i) ⁻¹ᵁ U)
    (sur : Function.Surjective ((p ≫ i).appLE U ⊤ inside).hom)
    (e : Γ(M,U) ≃ₗ[Γ(X,U)] Γ(X,U)) (a : Γ(A,⊤))
    (van : pullbackGlobalSections p ((Scheme.Modules.pullback i).obj A)
      (pullbackGlobalSections i A a) = 0) :
    e (resT U (α.app ⊤ a)) ∈ RingHom.ker ((p ≫ i).appLE U ⊤ inside).hom ^ 2 := by
  let m := RingHom.ker ((p ≫ i).appLE U ⊤ inside).hom
  have atPoint : pullbackGlobalSections (p ≫ i) A a = 0 := by
    refine (ConcreteCategory.congr_hom (pullbackGlobalSections_comp_hom p i A) a).symm.trans ?_
    rw [ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,van]
    exact map_zero (((Scheme.Modules.pullbackComp p i).hom.app A).app ⊤).hom
  have mem : resT U a ∈ m • (⊤ : Submodule Γ(X,U) Γ(A,U)) :=
    (Stacks.Conormal.pullbackSection_eq_zero_iff (p ≫ i) A inside hU
      (isAffineOpen_top _) sur (resT U a)).mp
        (pullbackSection_eq_zero_of_pullbackGlobalSections_eq_zero (p ≫ i) A a atPoint inside)
  let f : Γ(A,U) →ₗ[Γ(X,U)] Γ(M,U) :=
    { toFun := fun t => α.app U t
      map_add' := fun x y => (α.app U).hom.map_add x y
      map_smul' := fun r t => Scheme.Modules.Hom.app_smul α r t }
  have zero (b : Γ(A,U)) : e (f b) ∈ m :=
    (pullbackSection_eq_zero_iff_appLE_eq_zero (p ≫ i) M hU (isAffineOpen_top _)
      inside e (α.app U b)).mp (pullback_local_zero i p α kill inside b)
  have nat : f (resT U a) = resT U (α.app ⊤ a) :=
    PresheafOfModules.naturality_apply α.val (homOfLE (le_top : U ≤ ⊤)).op a
  rw [← nat]
  exact double_zero m (e.toLinearMap.comp f) zero _ mem

end
end FanoThreefolds.PanelE.GenusBound.Ratio
