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
@[instance_reducible] noncomputable local instance gradedPlaneTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}}

namespace Leading


set_option maxHeartbeats 480000 in
theorem restriction_fixed [IsIntegral X] (q : X ⟶ Spec (.of k))
    (j : Z ⟶ X) (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] (jd : j.ker = D)
    (M N : X.Modules) [im : Stacks.Ample.IsInvertibleModule X M]
    [inv : Stacks.Ample.IsInvertibleModule X N] (e : M ⊗ divisorSheaf D ≅ N)
    (x : globalSectionsOverField k q M) :
    recognitionRestriction q N j ((fixedResidualMultiply M D ≫ e.hom).app ⊤ x) = 0 := by
  by_cases h : x = 0
  · rw [h]
    have hz : (fixedResidualMultiply M D ≫ e.hom).app ⊤ 0 = 0 :=
      map_zero ((fixedResidualMultiply M D ≫ e.hom).app ⊤).hom
    exact (congrArg (recognitionRestriction q N j) hz).trans (map_zero (recognitionRestriction q N j))
  let b := (fixedResidualMultiply M D ≫ e.hom).app ⊤ x
  have rel : zeroScheme X N b ≤ D := by
    rw [show zeroScheme X N b = D * zeroScheme X M x from fixedResidual_zeroScheme_mul M N D e x h]
    exact fun _ => Ideal.mul_le_left
  refine (pullbackGlobalSections_eq_pullbackSectionTop j N b).symm.trans ?_
  apply (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X N b j).mpr
  rw [factorsThrough_ideal_iff_ideal_le_ker,jd]
  exact rel

set_option maxHeartbeats 630000 in
theorem read_mixed (q : X ⟶ Spec (.of k)) (j : Plane k ⟶ X)
    (hq : j ≫ q = projToSpecCoeff k 2)
    {L M : X.Modules} {n m : ℕ}
    {e : (Scheme.Modules.pullback j).obj L ≅ twist k n}
    {f : (Scheme.Modules.pullback j).obj M ≅ twist k m}
    {R : globalSectionsOverField k q L →ₗ[k] PlaneForms k n}
    {S : globalSectionsOverField k q M →ₗ[k] PlaneForms k m}
    (hr : Reads q j L n e R) (hs : Reads q j M m f S) :
    ∃ T : globalSectionsOverField k q (L ⊗ M) →ₗ[k] MvPolynomial (Fin 3) k,
      (∀ w, T w = 0 ↔ recognitionRestriction q (L ⊗ M) j w = 0) ∧
      ∀ x y, T (mix L M x y) = (R x).val * (S y).val := by
  obtain ⟨P,hp,kp⟩ := read_sections q j hq (L ⊗ M) (n+m) (productIso j L M n m e f)
  refine ⟨(polyGrading k 2 (n+m)).subtype.comp P, fun w => ?_, read_product q j hr hs hp⟩
  exact (show (P w).val = 0 ↔ P w = 0 from ⟨fun h => Subtype.ext h,
    fun h => congrArg Subtype.val h⟩).trans (kp w)

theorem read_square (q : X ⟶ Spec (.of k)) (j : Plane k ⟶ X)
    (hq : j ≫ q = projToSpecCoeff k 2)
    {L : X.Modules} [Stacks.Ample.IsInvertibleModule X L] {n : ℕ}
    {e : (Scheme.Modules.pullback j).obj L ≅ twist k n}
    {R : globalSectionsOverField k q L →ₗ[k] PlaneForms k n}
    (hr : Reads q j L n e R) :
    ∃ T : globalSectionsOverField k q (L ⊗ L) →ₗ[k] MvPolynomial (Fin 3) k,
      ∀ x y, T (productMap q L x y) = (R x).val * (R y).val := by
  obtain ⟨T,_,h⟩ := read_mixed q j hq hr hr
  refine ⟨T,fun x y => ?_⟩
  rw [productMap_apply]
  exact h x y

end Leading


end FanoThreefolds.PanelE.GenusEightRecognition
