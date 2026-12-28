import RationalCurves.RationalImageField
import RationalCurves.TangentByForms

/-! Tangency is tested at the generic point of the integral image curve.
The test uses its own function field and every K-derivation. Membership
in the subbundle means an actual linear combination of the local fields
acting on all affine functions, with a nonzero direction exhibited. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
namespace RationalCurves
noncomputable section
open Cone
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  {V : X.Modules} (i : V ⟶ Tangent.fields (overField K X))

def TangentAtGeneric (Γ' : IntegralCurve K X) : Prop :=
  ∃ U : X.Opens, IsAffineOpen U ∧ U ≤ Pfaffian.regular i ∧
    ∃ h : Γ'.ι (genericPoint Γ'.carrier) ∈ U,
      letI : Nonempty (Γ'.ι ⁻¹ᵁ U) := ⟨⟨genericPoint Γ'.carrier,h⟩⟩
      letI : Algebra K Γ'.carrier.functionField := (Data.Chart.constantsAt K Γ'.carrier).toAlgebra
      let g := (Γ'.carrier.germToFunctionField (Γ'.ι ⁻¹ᵁ U)).hom.comp (Γ'.ι.app U).hom
      (∃ (D : Derivation K Γ'.carrier.functionField Γ'.carrier.functionField)
        (a : Γ(X,U)), D (g a) ≠ 0) ∧
      ∀ D : Derivation K Γ'.carrier.functionField Γ'.carrier.functionField, InFields i g D

/-- The marked point itself lies on the curve. -/
def DirectedThrough (x : X) : Prop :=
  ∃ Γ' : IntegralCurve K X, Data.Chart.IsRational K Γ' ∧ TangentAtGeneric i Γ' ∧
    ∃ y : Γ'.carrier, Γ'.ι y = x

end
end RationalCurves
