import RationalCurves.MinorPrime

/-! Expand the two orders of coefficients in the test for nonradiality. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Ambient Ambient.Block ProjectiveFactorEquationVanishes
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600

variable {C : Scheme.{u}} {L : C.Modules} [L.IsLineBundle] {k N : ℕ}
  {U A : C.Opens} {x : Γ(L,U)} (h : IsFrame L U x) (a : A ≤ U)
  (q : Fin k) (I J : Fin (size q) → Fin (N+1)) (v : Fin (N+1) → Γ(C,A))
variable {Z : Scheme.{u}} (j : Z ⟶ (space L k (N+1)).left) {D : Z.Opens}
    (l : D ≤ (j ≫ (space L k (N+1)).hom) ⁻¹ᵁ A)
variable (s : Fin (N+1) → Γ(base j,⊤))
    (hs : ∀ i, (base j).res (le_top : D ≤ ⊤) (s i) =
      ((j ≫ (space L k (N+1)).hom).appLE A D l).hom (v i) •
       pullbackSectionsOn (j ≫ (space L k (N+1)).hom) L A D l (L.res a x))

include hs in
theorem cross_expanded (ha : IsAffineOpen A) (z : Z) (hz : z ∈ D) :
    ¬ IsZeroAt (moduleTensorSection (component q I j) (monomialOn _ ⊤ s (size q) J) -
      moduleTensorSection (component q J j) (monomialOn _ ⊤ s (size q) I)) z ↔
      (algebra L k (N+1)).sectionsUnitHom A (∏ t, v (J t)) *
          (∏ t, variableSection k (N+1) h a q (I t)) -
        (algebra L k (N+1)).sectionsUnitHom A (∏ t, v (I t)) *
          (∏ t, variableSection k (N+1) h a q (J t)) ∉
          (prime j ha z (l hz)).asHomogeneousIdeal :=
  detects h a q I J v j l s hs ha z hz

#check cross_expanded
#check local_cross
#check pulled_test
#print axioms Ambient.Block.seed_res
#print axioms Ambient.Block.seed_eval
#print axioms Ambient.Block.res_diff
#print axioms Ambient.Block.ofPiece_sub
#print axioms Ambient.Block.minor
#print axioms Ambient.Block.comparison
#print axioms Ambient.Block.of_comparison
#print axioms Ambient.Block.evaluated
#print axioms Ambient.Block.pulledMinor
#print axioms Ambient.Block.pulled_eq
#print axioms Ambient.Block.pulled_test
#print axioms Ambient.Block.local_cross
#print axioms Ambient.Block.detects
#print axioms cross_expanded
end
end RationalCurves
