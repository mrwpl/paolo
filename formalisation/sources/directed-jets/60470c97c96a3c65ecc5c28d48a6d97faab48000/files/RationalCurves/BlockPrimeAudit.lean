import RationalCurves.BlockPrimeTest

/-! Test an actual tensor at the maximal ideal of the pulled-back stalk.
The Proj term is the corresponding homogeneous prime on the base chart. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Ambient Ambient.Block
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600

variable {C : Scheme.{u}} {L : C.Modules} [L.IsLineBundle] {k r : ℕ}
  {U A : C.Opens} {x : Γ(L,U)} (h : IsFrame L U x) (a : A ≤ U)
  (q : Fin k) (I : Fin (k.factorial / (q.val+1)) → Fin r)
  {Z : Scheme.{u}} (j : Z ⟶ (space L k r).left)
  (ha : IsAffineOpen A) (z : Z) (hz : (j ≫ (space L k r).hom) z ∈ A)

theorem prime_expanded :
    (line q j).presheaf.germ ⊤ z trivial (component q I j) ∉
      (IsLocalRing.maximalIdeal (Z.presheaf.stalk z)) •
      (⊤ : Submodule (Z.presheaf.stalk z) ((line q j).stalk z)) ↔
    (∏ t, variableSection k r h a q (I t)) ∉
      ((Scheme.relativeProj.affineIso (algebra L k r) ⟨A,ha⟩).hom
        ⟨j z,hz⟩).asHomogeneousIdeal :=
  component_prime h a q I j ha z hz

theorem simultaneous_nonvanishing {Z : Scheme.{u}} (j : Z ⟶ (space L k r).left) (z : Z) :
    ∃ (q : Fin k) (b : Fin r), (line q j).presheaf.germ ⊤ z trivial
      (component q (fun _ => b) j) ∉ (IsLocalRing.maximalIdeal (Z.presheaf.stalk z)) •
      (⊤ : Submodule (Z.presheaf.stalk z) ((line q j).stalk z)) :=
  pure_nonvanish j z

#check prime_expanded
#check simultaneous_nonvanishing
#check Value.zeroAt_pull
#check Block.component_prime
#print axioms Value.zeroAt
#print axioms Value.zeroAt_top
#print axioms Value.zeroAt_res
#print axioms Value.zeroAt_map
#print axioms Value.zeroAt_iso
#print axioms Value.zeroAt_unit
#print axioms Value.zeroAt_pull
#print axioms Value.zeroAt_open
#print axioms Value.zeroAt_eval
#print axioms Value.section_at_prime
#print axioms Ambient.Block.variable_cover
#print axioms Ambient.Block.some_word
#print axioms Ambient.Block.some_degree
#print axioms Ambient.Block.component_zero
#print axioms Ambient.Block.prime
#print axioms Ambient.Block.entry_prime
#print axioms Ambient.Block.component_prime
#print axioms Ambient.Block.some_component
#print axioms Ambient.Block.pure_nonvanish
#print axioms prime_expanded
#print axioms simultaneous_nonvanishing
end
end RationalCurves
