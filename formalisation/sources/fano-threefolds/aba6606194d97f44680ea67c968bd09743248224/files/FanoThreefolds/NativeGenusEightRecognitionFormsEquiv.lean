import FanoThreefolds.NativeGenusBoundRatioDimension

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelB.LinearSection (One)
open FanoThreefolds.PanelG.RegularCut (cutTwist)

universe u
namespace FanoThreefolds.PanelE.GenusEightRecognition
open LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}} {n : ℕ}

/-- A complete system identifies the original vector space with the ambient
linear forms. This applies also to the non-embedded projected system. -/
theorem forms_equiv (s : X ⟶ Spec (.of k))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    (comp : CompletePolarization s j)
    (M : X.Modules) (e : cutTwist j 1 ≅ M) :
    ∃ f : globalSectionsOverField k s M ≃ₗ[k] One k n,
      ∀ x, e.hom.app ⊤ (restrictForms j 1 (f x)) = x := by
  obtain ⟨face,_,full⟩ := comp
  subst s
  let q := j ≫ projToSpecCoeff k n
  let T := (globalSectionsOverFieldMap k q e.hom).hom
  have iso : Function.Bijective T := by
    refine ⟨fun _ _ h => Scheme.Modules.hom_app_injective e (op ⊤) h,?_⟩
    intro y
    exact ⟨e.inv.val.app (op ⊤) y,
      congrArg (fun g : M ⟶ M => g.val.app (op ⊤) y) e.inv_hom_id⟩
  have bij : Function.Bijective (restrictForms j 1) :=
    full.comp (Stacks.ProjectiveSpace.Cohomology.bijective_degreeSection (A:=k) n 1)
  let E := LinearEquiv.ofBijective (T.comp (restrictForms j 1)) (iso.comp bij)
  exact ⟨E.symm,fun x => E.apply_symm_apply x⟩


end FanoThreefolds.PanelE.GenusEightRecognition
