import RationalCurves.BlockFactor

/-! Independent minor-to-factorization check. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Ambient ProjectiveFactorEquationVanishes
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600

theorem radial_factor_expanded {C Z : Scheme.{u}} {L : C.Modules} [L.IsLineBundle] {k N : ℕ}
    (j : Z ⟶ (space L k (N+1)).left)
    (s : Fin (N+1) → Γ((Scheme.Modules.pullback (j ≫ (space L k (N+1)).hom)).obj L,⊤))
    (hg : ∀ z : Z, ∃ (U : Z.Opens) (_ : z ∈ U) (i : Fin (N+1)),
      IsFrame _ U (((Scheme.Modules.pullback (j ≫ (space L k (N+1)).hom)).obj L).res le_top (s i)))
    (h : ∀ (q : Fin k) (I J : Fin (k.factorial / (q.val+1)) → Fin (N+1)),
      moduleTensorSection (Block.component q I j) (monomialOn _ ⊤ s _ J) =
        moduleTensorSection (Block.component q J j) (monomialOn _ ⊤ s _ I)) :
    ∃ t : Fin k → Γ((Scheme.Modules.pullback j).obj (twist L k (N+1) k.factorial),⊤),
      ∀ (q : Fin k) (I : Fin (k.factorial / (q.val+1)) → Fin (N+1)),
        Block.component q I j = moduleTensorSection (t q) (monomialOn _ ⊤ s _ I) :=
  Block.trivial_factor j s hg h

#check radial_factor_expanded
#check Radial.factor
#print axioms Ambient.Radial.Spans
#print axioms Ambient.Radial.Aligned
#print axioms Ambient.Radial.divide
#print axioms Ambient.Radial.factor
#print axioms Ambient.Radial.pure
#print axioms Ambient.Radial.spans_pow
#print axioms Ambient.Radial.tensor_factor
#print axioms Ambient.Block.seed
#print axioms Ambient.Block.AllRadial
#print axioms Ambient.Block.trivial_factor
#print axioms radial_factor_expanded
end
end RationalCurves
