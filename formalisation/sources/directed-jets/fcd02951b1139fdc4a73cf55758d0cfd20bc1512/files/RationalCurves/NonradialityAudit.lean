import RationalCurves.Nonradiality

/-! Check the direct sum, factorization and the actual global minors separately. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Ambient CategoryTheory.Limits CurveDegree ProjectiveFactorEquationVanishes
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600

theorem block_mono_expanded {C Z : Scheme.{u}} {L : C.Modules} [L.IsLineBundle] {k r : ℕ}
    (j : Z ⟶ (space L k r).left) :
    ∃ φ : dual ((Scheme.Modules.pullback j).obj (twist L k r k.factorial)) ⟶
        ⨁ fun a : Σ q : Fin k, (Fin (k.factorial / (q.val+1)) → Fin r) =>
          tensorPow ((Scheme.Modules.pullback (j ≫ (space L k r).hom)).obj L)
            (k.factorial / (a.1.val+1)),
      Mono φ ∧ ∀ (q : Fin k) (I : Fin (k.factorial / (q.val+1)) → Fin r),
        φ ≫ biproduct.π (Block.summand j) ⟨q,I⟩ =
          Arrows.coordinate _ _ (Block.component q I j) :=
  ⟨Block.inclusion j,Block.injective j,Block.column j⟩

theorem nonradial_expanded {K : Type u} [Field K] (R : AlgebraicGeometry.Proj.SchemeOver K)
    [IsIntegral R.scheme] [IsNoetherian R.scheme] [IsProper R.toBase]
    (hR : topologicalKrullDim R.scheme ≤ 1)
    {C : Scheme.{u}} {L : C.Modules} [L.IsLineBundle] {k N : ℕ}
    (j : R.scheme ⟶ (space L k (N+1)).left)
    (s : Fin (N+1) → Γ((Scheme.Modules.pullback (j ≫ (space L k (N+1)).hom)).obj L,⊤))
    (hn : deg R hR ((Scheme.Modules.pullback j).obj (twist L k (N+1) k.factorial)) < 0)
    (hs : ∀ z : R.scheme, ∃ (U : R.scheme.Opens) (_ : z ∈ U) (i : Fin (N+1)),
      IsFrame _ U ((Block.base j).res le_top (s i))) :
    ∃ (q : Fin k) (I J : Fin (k.factorial / (q.val+1)) → Fin (N+1)),
      ∀ U : R.scheme.Opens, Nonempty U →
        (Block.doubleLine j q).res (le_top : U ≤ ⊤)
          (moduleTensorSection (Block.component q I j) (monomialOn _ ⊤ s _ J) -
           moduleTensorSection (Block.component q J j) (monomialOn _ ⊤ s _ I)) ≠ 0 :=
  Block.nonzero_minor R hR j s hn hs

#check Block.factor_arrow
#check block_mono_expanded
#check nonradial_expanded
#check Arrows.obstruction
#print axioms Ambient.Arrows.to_unit_zero
#print axioms Ambient.Arrows.obstruction
#print axioms Ambient.Block.Index
#print axioms Ambient.Block.common
#print axioms Ambient.Block.base
#print axioms Ambient.Block.summand
#print axioms Ambient.Block.W
#print axioms Ambient.Block.inclusion
#print axioms Ambient.Block.injective
#print axioms Ambient.Block.column
#print axioms Ambient.Block.constants
#print axioms Ambient.Block.seed_map
#print axioms Ambient.Block.factor_arrow
#print axioms Ambient.Block.doubleLine
#print axioms Ambient.Block.cross
#print axioms Ambient.Block.nonradial
#print axioms Ambient.Block.nonzero_minor
#print axioms block_mono_expanded
#print axioms nonradial_expanded
end
end RationalCurves
