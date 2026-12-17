import FanoThreefolds.NativeGenusBoundCubicProducts
import FanoThreefolds.NativeGenusBoundResidualRank
import FanoThreefolds.LowGenusFormRestriction
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.TwistGlobalSectionsPolynomial
import StacksFrontier.AlgebraicGeometry.TwistDataFromChart.Basic

/-! Restrict the actual products to a plane carrying the cubic polarization. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open FanoThreefolds.PanelB (polarizationProduct)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point
open Products

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

@[instance_reducible] noncomputable local instance planeProductTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Z : Scheme.{u}}

private noncomputable def asForms (k : Type u) [Field k] (n : ℕ) :
    PlaneForms k n ≃ₗ[k] globalSectionsOverField k (projToSpecCoeff k 2)
      (twistingSheaf (polyGrading k 2) (n : ℤ)) :=
  LinearEquiv.ofBijective (LowGenus.formSection k 2 n)
    (Stacks.ProjectiveSpace.Cohomology.bijective_degreeSection_mvPolynomial k 2 n)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
private theorem plane_forms_mul (x y : PlaneForms k 3) :
    let P := AlgebraicGeometry.Proj (polyGrading k 2)
    let T : P.Modules := twistingSheaf (polyGrading k 2) 3
    let m : T ⊗ T ⟶ twistingSheaf (polyGrading k 2) 6 :=
      Stacks.AlgebraicGeometry.ProjInvertibleLocus.twistMultiplicationMap (polyGrading k 2) 3 3
    m.app ⊤ (polarizationProduct T (asForms k 3 x) (asForms k 3 y)) =
      asForms k 6 ⟨x.val * y.val,MvPolynomial.IsHomogeneous.mul
        (show MvPolynomial.IsHomogeneous x.val 3 from x.property)
        (show MvPolynomial.IsHomogeneous y.val 3 from y.property)⟩ :=
  Stacks.AlgebraicGeometry.TwistDataFromChart.absoluteTwistProduct_degreeSection
    (polyGrading k 2) 3 3 x y

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
private theorem plane_forms (q : AlgebraicGeometry.Proj (polyGrading k 2) ⟶ Spec (.of k))
    (hq : q = projToSpecCoeff k 2) :
    let P := AlgebraicGeometry.Proj (polyGrading k 2)
    let T : P.Modules := twistingSheaf (polyGrading k 2) 3
    ∃ R : globalSectionsOverField k q T ≃ₗ[k] PlaneForms k 3,
    ∃ S : globalSectionsOverField k q (T ⊗ T) →ₗ[k] MvPolynomial (Fin 3) k,
      ∀ x y : globalSectionsOverField k q T,
        S (polarizationProduct T x y) = (R x).val * (R y).val := by
  subst q
  intro P T
  let m : T ⊗ T ⟶ twistingSheaf (polyGrading k 2) 6 :=
    Stacks.AlgebraicGeometry.ProjInvertibleLocus.twistMultiplicationMap (polyGrading k 2) 3 3
  let t := (globalSectionsOverFieldMap k (projToSpecCoeff k 2) m).hom
  let S := (PlaneForms k 6).subtype.comp ((asForms k 6).symm.toLinearMap.comp t)
  refine ⟨(asForms k 3).symm,S,?_⟩
  intro x y
  obtain ⟨a,rfl⟩ := (asForms k 3).surjective x
  obtain ⟨b,rfl⟩ := (asForms k 3).surjective y
  refine Eq.trans (b := a.val * b.val) ?_
    (congrArg₂ (fun u v : PlaneForms k 3 => u.val * v.val)
      ((asForms k 3).symm_apply_apply a) ((asForms k 3).symm_apply_apply b)).symm
  let z : PlaneForms k 6 := ⟨a.val * b.val,MvPolynomial.IsHomogeneous.mul
    (show MvPolynomial.IsHomogeneous a.val 3 from a.property)
    (show MvPolynomial.IsHomogeneous b.val 3 from b.property)⟩
  have h : t (polarizationProduct T (asForms k 3 a) (asForms k 3 b)) = asForms k 6 z :=
    plane_forms_mul a b
  exact congrArg Subtype.val ((congrArg (asForms k 6).symm h).trans
    ((asForms k 6).symm_apply_apply z))

set_option maxHeartbeats 500000 in
private theorem product_on_subscheme (s : X ⟶ Spec (.of k)) (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] (j : Z ⟶ X) (T : Z.Modules)
    (e : (Scheme.Modules.pullback j).obj M ≅ T) :
    ∃ r : globalSectionsOverField k s M →ₗ[k] globalSectionsOverField k (j ≫ s) T,
    ∃ t : globalSectionsOverField k s (M ⊗ M) →ₗ[k] globalSectionsOverField k (j ≫ s) (T ⊗ T),
      (∀ x, r x = 0 ↔ recognitionRestriction s M j x = 0) ∧
      ∀ x y, t (productMap s M x y) = polarizationProduct T (r x) (r y) := by
  let c := Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso j M M
  let u := (globalSectionsOverFieldMap k (j ≫ s) e.hom).hom
  let r := u.comp (recognitionRestriction s M j)
  let t := (globalSectionsOverFieldMap k (j ≫ s) (c ≪≫ (e ⊗ᵢ e)).hom).hom.comp
    (recognitionRestriction s (M ⊗ M) j)
  refine ⟨r,t,?_,?_⟩
  · have inj : Function.Injective u := fun _ _ h => Scheme.Modules.hom_app_injective e (op ⊤) h
    intro x
    exact ⟨fun h => inj (h.trans (map_zero u).symm),
      fun h => (congrArg u h).trans (map_zero u)⟩
  · intro x y
    rw [productMap_apply]
    have hc : c.hom.app ⊤ (pullbackSectionTop j (M ⊗ M) (polarizationProduct M x y)) =
        polarizationProduct ((Scheme.Modules.pullback j).obj M)
          (pullbackSectionTop j M x) (pullbackSectionTop j M y) :=
      PanelB.polarizationProduct_pullbackSectionTop j M x y
    exact (congrArg ((e ⊗ᵢ e).hom.app ⊤) hc).trans
      (Stacks.SheafOfModules.tensorSections_tensorMapAt Z.sheaf.obj Z.ringCatSheaf.property
        (op ⊤) _ T _ T e.hom e.hom (pullbackSectionTop j M x) (pullbackSectionTop j M y))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem plane_product_map (s : X ⟶ Spec (.of k)) (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] (j : AlgebraicGeometry.Proj (polyGrading k 2) ⟶ X)
    (hj : j ≫ s = projToSpecCoeff k 2)
    (e : (Scheme.Modules.pullback j).obj M ≅ twistingSheaf (polyGrading k 2) 3) :
    ∃ R : globalSectionsOverField k s M →ₗ[k] PlaneForms k 3,
    ∃ S : globalSectionsOverField k s (M ⊗ M) →ₗ[k] MvPolynomial (Fin 3) k,
      (∀ x, R x = 0 ↔ recognitionRestriction s M j x = 0) ∧
      ∀ x y, S (productMap s M x y) = (R x).val * (R y).val := by
  obtain ⟨r,t,ker,mul⟩ := product_on_subscheme s M j _ e
  obtain ⟨A,B,prod⟩ := plane_forms (j ≫ s) hj
  refine ⟨A.toLinearMap.comp r,B.comp t,?_,?_⟩
  · intro x
    exact (A.map_eq_zero_iff).trans (ker x)
  · intro x y
    exact (congrArg B (mul x y)).trans (prod (r x) (r y))

end FanoThreefolds.PanelE.GenusBound.Point
