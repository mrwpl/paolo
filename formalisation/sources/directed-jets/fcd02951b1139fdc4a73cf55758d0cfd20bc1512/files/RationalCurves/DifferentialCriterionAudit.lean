import RationalCurves.TangentByForms

/-! Characteristic-free subbundle criterion and the full tangent case. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  {F : Type*} [Field F] [Algebra K F] {U : X.Opens}
  {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)} {n r : ℕ}

theorem full_expanded [IsIso i] (ha : IsAffineOpen U) (c : Pfaffian.SplitFrame i U r)
    (B : BundleFrame (Omega (overField K X)) U (Fin n))
    (g : Γ(X,U) →+* F) (hg : g.comp (fieldOn K U) = algebraMap K F)
    (D : Derivation K F F) :
    ∃ m : ℕ, ∃ v : Fin m → Γ(V,U), ∃ t : Fin m → F, ∀ a : Γ(X,U),
      D (g a) = ∑ j, g (dualPair (i.app U (v j)) le_rfl (Tangent.d (overField K X) a)) * t j :=
  in_full ha c B g hg D

#check full_expanded
#check Cone.in_fields
#check Extension.forms_on_affine
#print axioms Extension.relative_forms
#print axioms Extension.forms_on_affine
#print axioms Pfaffian.expand_on_frame
#print axioms Pfaffian.full_kernel
#print axioms Cone.InFields
#print axioms Cone.in_fields
#print axioms Cone.in_full
#print axioms full_expanded
end
end RationalCurves
