import RationalCurves.BlockDegreeCut

/-! Independently spell out the local tensor formula and vanishing
of the entire evaluated tensor tuple over any negative test curve. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Ambient Ambient.Block CurveDegree
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600

variable {C : Scheme.{u}} {L : C.Modules} [L.IsLineBundle] {k r : ℕ}
  {U V A B : C.Opens} {x : Γ(L,U)} {y : Γ(L,V)}
  (h : IsFrame L U x) (a : A ≤ U)
  (q : Fin k) (I : Fin (Block.size q) → Fin r)
variable {Z : Scheme.{u}} (j : Z ⟶ (space L k r).left) {D E : Z.Opens}
    (l : D ≤ (j ≫ (space L k r).hom) ⁻¹ᵁ A)

theorem component_expanded :
    (line q j).res (le_top : D ≤ ⊤) (component q I j) =
    moduleTensorSection
      (pullbackSectionsOn j (twist L k r k.factorial) ((space L k r).hom ⁻¹ᵁ A) D l
        ((ProjectiveSections.compare (algebra L k r) k.factorial).app A (coeff h a q I)))
      (framePow (pullbackSectionsOn (j ≫ (space L k r).hom) L A D l (L.res a x))
        (k.factorial / (q.val+1))) :=
  component_on h a q I j l

theorem cutoff_expanded {K : Type u} [Field K] (R : AlgebraicGeometry.Proj.SchemeOver K)
    [IsIntegral R.scheme] [IsNoetherian R.scheme] [IsProper R.toBase]
    (hd : topologicalKrullDim R.scheme ≤ 1)
    (u : R.scheme ⟶ (space L k r).left) (b : ℕ)
    (e : b * deg R hd ((Scheme.Modules.pullback u).obj (twist L k r k.factorial)) +
      k.factorial * deg R hd ((Scheme.Modules.pullback (u ≫ (space L k r).hom)).obj L) < 0)
    (hn : deg R hd ((Scheme.Modules.pullback u).obj (twist L k r k.factorial)) < 0) :
    ∀ q : Fin k, b < q.val + 1 → ∀ I : Fin (k.factorial / (q.val+1)) → Fin r,
      component q I u = 0 :=
  fun q hb I => Block.cutoff R hd u q b e hn hb I

#check component_expanded
#check cutoff_expanded
#check Block.entry_zero
#print axioms Ambient.Block.line
#print axioms Ambient.Block.piece
#print axioms Ambient.Block.piece_res
#print axioms Ambient.Block.piece_change
#print axioms Ambient.Block.glue
#print axioms Ambient.Block.component
#print axioms Ambient.Block.component_on
#print axioms Ambient.Block.tensor_inj
#print axioms Ambient.Block.piece_zero
#print axioms Ambient.Block.entry_zero
#print axioms Ambient.Block.component_degree
#print axioms Ambient.Block.smaller
#print axioms Ambient.Block.cutoff
#print axioms component_expanded
#print axioms cutoff_expanded
end
end RationalCurves
