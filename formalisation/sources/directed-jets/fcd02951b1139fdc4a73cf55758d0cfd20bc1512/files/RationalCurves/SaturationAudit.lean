import RationalCurves.SaturatedInCodimensionOne
import MiyaokaMori.AlgebraicGeometry.Varieties.Smooth.Stacks056s

/-! A saturated coherent subsheaf of the tangent sheaf has a subbundle
neighbourhood of every point of codimension one. Check the actual
cokernel and splitting maps, with no blanket subbundle assumption. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
    [Smooth (Cone.overField K X)] [IsIntegral X] {V : X.Modules} [V.IsCoherent]

theorem saturated_regular (i : V ⟶ dualSheaf (Omega (Cone.overField K X))) [Mono i]
    (hs : ∀ y : X, Module.IsTorsionFree (X.presheaf.stalk y) ((cokernel i).stalk y))
    {x : X} (hx : x ∈ Pfaffian.regular i) :
    genericPoint X ∈ Pfaffian.regular i ∧
    ∀ z : X, Order.coheight z = 1 → ∃ (A : X.Opens) (_ : z ∈ A) (r : ℕ),
      Nonempty (BundleFrame V A (Fin r)) ∧ ∀ B : X.Opens, B ≤ A →
        ∃ π : Γ(dualSheaf (Omega (Cone.overField K X)),B) →ₗ[Γ(X,B)] Γ(V,B),
          ∀ v, π (i.app B v) = v := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (Cone.overField K X)
  have := isRegular_of_smoothOver (k := K) X
    (show Smooth (Cone.overField K X) from inferInstance)
  have := Omega_isFiniteType (Cone.overField K X)
  have := isLocallyFree_omega_of_smooth (Cone.overField K X)
  have h := Pfaffian.big i hs hx
  exact ⟨h.1,fun z hz => Pfaffian.regular_iff.mp (h.2 z hz)⟩

#check @saturated_regular
#print axioms saturated_regular
#print axioms Pfaffian.free_near
#print axioms Pfaffian.frame_near
#print axioms Pfaffian.linearSection
#print axioms Pfaffian.injective_section
#print axioms Pfaffian.exact_on_open
#print axioms Pfaffian.section_near
#print axioms Pfaffian.split_near
#print axioms Pfaffian.torsion_free_sub
#print axioms Pfaffian.quotient_coherent
#print axioms Pfaffian.big

end
end RationalCurves
