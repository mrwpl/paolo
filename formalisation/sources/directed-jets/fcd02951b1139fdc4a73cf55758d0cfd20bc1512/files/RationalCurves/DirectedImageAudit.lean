import RationalCurves.RationalCurveThrough

/-! Expand the rational image, its intrinsic nonzero direction, the containment in V and the point incidence. -/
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
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r : ℕ}



local instance filled (Y : Scheme.{u}) [Nonempty Y] :
    Nonempty (⊤ : Y.Opens) := ⟨⟨Classical.arbitrary Y,trivial⟩⟩

theorem directed_image_expanded (A : d.Chart n r) [IsProper (overField K X)]
    (hc : CharZero K ∨ IsIso i) (b : ℕ) (x : X) (h : A.Through b x) :
  ∃ Γ' : IntegralCurve K X,
    (∃ e : Γ'.carrier.functionField ≃+* RatFunc K,
      ∀ a : K, e (Γ'.carrier.germToFunctionField ⊤ (fieldOn K (⊤ : Γ'.carrier.Opens) a)) =
        algebraMap K (RatFunc K) a) ∧
    (∃ U : X.Opens, IsAffineOpen U ∧ U ≤ Pfaffian.regular i ∧
      ∃ h : Γ'.ι (genericPoint Γ'.carrier) ∈ U,
        letI : Nonempty (Γ'.ι ⁻¹ᵁ U) := ⟨⟨genericPoint Γ'.carrier,h⟩⟩
        letI : Algebra K Γ'.carrier.functionField := (Data.Chart.constantsAt K Γ'.carrier).toAlgebra
        let g := (Γ'.carrier.germToFunctionField (Γ'.ι ⁻¹ᵁ U)).hom.comp (Γ'.ι.app U).hom
        (∃ (D : Derivation K Γ'.carrier.functionField Γ'.carrier.functionField) (a : Γ(X,U)),
          D (g a) ≠ 0) ∧
        ∀ D : Derivation K Γ'.carrier.functionField Γ'.carrier.functionField,
          ∃ m : ℕ, ∃ v : Fin m → Γ(V,U), ∃ t : Fin m → Γ'.carrier.functionField,
            ∀ a : Γ(X,U), D (g a) = ∑ j, g (dualPair (i.app U (v j)) le_rfl
              (Tangent.d (overField K X) a)) * t j) ∧
    ∃ y : Γ'.carrier, Γ'.ι y = x :=
  A.through_directed hc b x h

#check directed_image_expanded
#check TangentAtGeneric
#check Cone.Data.Chart.through_directed
#print axioms TangentAtGeneric
#print axioms DirectedThrough
#print axioms Cone.Data.Chart.Parametrization.tangent
#print axioms Cone.Data.Chart.through_directed
#print axioms directed_image_expanded
end
end RationalCurves
