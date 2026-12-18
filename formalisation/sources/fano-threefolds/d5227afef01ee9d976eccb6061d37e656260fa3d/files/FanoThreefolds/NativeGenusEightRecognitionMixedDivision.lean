import FanoThreefolds.NativeGenusEightRecognitionMixedLeading


open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Picard (schemePullbackClassHom)
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open ProjectiveSpectrum.Proj (twistingSheaf twistTensorIsoTwist degreeSection)
open FanoThreefolds.PanelB (polarizationProduct)

universe u
namespace FanoThreefolds.PanelE.GenusEightRecognition
open GenusBound GenusBound.Point GenusBound.Products GenusBound.Flag

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] recognitionDivisorInvertible PanelG.RegularCut.cutBaseInvertible
@[instance_reducible] noncomputable local instance mixedDivisionTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}}

namespace Leading


private theorem factor_right {C : Type*} [Category* C] [MonoidalCategory C]
    (A B D N : C) (d : 𝟙_ C ⟶ D) (e : B ⊗ D ⟶ N) :
    (ρ_ (A ⊗ B)).inv ≫ (A ⊗ B) ◁ d ≫ (α_ A B D).hom ≫ (𝟙 A ⊗ₘ e) =
      𝟙 A ⊗ₘ ((ρ_ B).inv ≫ B ◁ d ≫ e) := by
  simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.whiskerLeft_comp,
    whiskerLeft_rightUnitor_inv, Category.assoc, associator_naturality_right_assoc]

set_option maxHeartbeats 560000 in
/-- Mixed sections of M and M(E) vanishing along the exceptional divisor are
obtained by multiplying the tensor square by that divisor.
The two displayed product rules also fix the signs of both comparisons. -/
theorem mixed_division (q : X ⟶ Spec (.of k)) (j : Z ⟶ X)
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] (jd : j.ker = D)
    (M N : X.Modules) [im : Stacks.Ample.IsInvertibleModule X M]
    [in' : Stacks.Ample.IsInvertibleModule X N] (e : M ⊗ divisorSheaf D ≅ N) :
    ∃ F : globalSectionsOverField k q M →ₗ[k] globalSectionsOverField k q N,
    ∃ T : globalSectionsOverField k q (M ⊗ M) →ₗ[k] globalSectionsOverField k q (M ⊗ N),
    ∃ U : globalSectionsOverField k q (M ⊗ N) →ₗ[k] globalSectionsOverField k q (N ⊗ N),
      Function.Injective F ∧
      (∀ x, F x = (fixedResidualMultiply M D ≫ e.hom).app ⊤ x) ∧
      (∀ z, recognitionRestriction q (M ⊗ N) j z = 0 → ∃ w, T w = z) ∧
      (∀ x y, T (productMap q M x y) = mix M N x (F y)) ∧
      (∀ x y, U (mix M N x y) = productMap q N (F x) y) := by
  letI : Stacks.Ample.IsInvertibleModule X (M ⊗ M) :=
    Stacks.SheafOfModules.isInvertible_schemeTensor X M M im im
  letI : Stacks.Ample.IsInvertibleModule X (M ⊗ N) :=
    Stacks.SheafOfModules.isInvertible_schemeTensor X M N im in'
  let g := fixedResidualMultiply M D ≫ e.hom
  let F := (globalSectionsOverFieldMap k q g).hom
  let T := (globalSectionsOverFieldMap k q (𝟙 M ⊗ₘ g)).hom
  let U := (globalSectionsOverFieldMap k q (g ⊗ₘ 𝟙 N)).hom
  refine ⟨F,T,U,(divide_cartier M N D e).1,fun _ => rfl,?_,?_,?_⟩
  · intro z hv
    have fac : pullbackGlobalSections j (M ⊗ N) z = 0 :=
      (pullbackGlobalSections_eq_pullbackSectionTop j (M ⊗ N) z).trans hv
    have mem := (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X (M ⊗ N) z j).mp fac
    rw [factorsThrough_ideal_iff_ideal_le_ker,jd] at mem
    let b := (α_ M M (divisorSheaf D)) ≪≫ (Iso.refl M ⊗ᵢ e)
    have rel : fixedResidualMultiply (M ⊗ M) D ≫ b.hom = (𝟙 M ⊗ₘ g) := by
      unfold fixedResidualMultiply
      rw [Category.assoc]
      exact factor_right M M (divisorSheaf D) N
        ((divisorSheaf D).unitHomEquiv.symm (Stacks.Divisors.canonicalSection' D)) e.hom
    obtain ⟨w,hw⟩ := (divide_cartier (M ⊗ M) (M ⊗ N) D b).2 z mem
    rw [rel] at hw
    exact ⟨w,hw⟩
  · intro x y
    rw [productMap_apply]
    exact Stacks.SheafOfModules.tensorSections_tensorMapAt X.sheaf.obj X.ringCatSheaf.property
      (op ⊤) M M M N (𝟙 M) g x y
  · intro x y
    rw [productMap_apply]
    exact Stacks.SheafOfModules.tensorSections_tensorMapAt X.sheaf.obj X.ringCatSheaf.property
      (op ⊤) M N N N g (𝟙 N) x y

end Leading

end FanoThreefolds.PanelE.GenusEightRecognition
