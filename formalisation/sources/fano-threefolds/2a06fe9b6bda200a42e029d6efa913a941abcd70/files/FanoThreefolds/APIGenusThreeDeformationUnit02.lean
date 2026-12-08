import FanoThreefolds.APIGenusThreeDeformationTarget
import FanoThreefolds.SexticFamilySmooth
import StacksFrontier.RingTheory.GradedAlgebra.LiftPresentation

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Stacks.RingTheory.HomogeneousQuotient

universe u
namespace FanoThreefolds.PanelE.API20261208
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

def coverWeights (i : Fin 6) : ℕ := if i.val = 5 then 2 else 1

structure WeightedPair (R : Type u) [CommRing R] where
  quadric : weightedHomogeneousSubmodule R coverWeights 2
  quartic : weightedHomogeneousSubmodule R coverWeights 4

namespace WeightedPair
variable {R S : Type u} [CommRing R] [CommRing S]

@[ext] theorem ext_forms {W V : WeightedPair R}
    (q : W.quadric.val = V.quadric.val) (g : W.quartic.val = V.quartic.val) : W = V := by
  cases W; cases V; congr <;> exact Subtype.ext ‹_›

def ideal (W : WeightedPair R) : HomogeneousIdeal (weightedHomogeneousSubmodule R coverWeights) :=
  ⟨Ideal.span {W.quadric.val, W.quartic.val}, Ideal.homogeneous_span _ _ (by
    rintro p (rfl | hp)
    · exact ⟨2, W.quadric.property⟩
    · obtain rfl := Set.mem_singleton_iff.mp hp
      exact ⟨4, W.quartic.property⟩)⟩

abbrev coordinateRing (W : WeightedPair R) := MvPolynomial (Fin 6) R ⧸ W.ideal.toIdeal
abbrev grading (W : WeightedPair R) := quotientGrading (weightedHomogeneousSubmodule R coverWeights) W.ideal
abbrev model (W : WeightedPair R) : Scheme.{u} := AlgebraicGeometry.Proj W.grading

def toSpec (W : WeightedPair R) : W.model ⟶ Spec (.of R) :=
  Proj.toSpecZero W.grading ≫ Spec.map (CommRingCat.ofHom (algebraMap R (W.grading 0)))

theorem proper (W : WeightedPair R) : IsProper W.toSpec := by
  have hfg := weightedHomogeneousSubmodule_fg R coverWeights (by decide : ∀ i, coverWeights i ≠ 0) 0
  let q := (W.ideal.toIdeal.restrictScalars R).mkQ
  letI : Module.Finite R (W.grading 0) :=
    (Module.Finite.iff_fg (N := (weightedHomogeneousSubmodule R coverWeights 0).map q)).mpr (hfg.map q)
  exact Proj.isProper_toSpecZero_comp_algebraMap W.grading

def map (W : WeightedPair R) (φ : R →+* S) : WeightedPair S :=
  ⟨⟨MvPolynomial.map φ W.quadric.val, MvPolynomial.IsWeightedHomogeneous.map W.quadric.property φ⟩,
   ⟨MvPolynomial.map φ W.quartic.val, MvPolynomial.IsWeightedHomogeneous.map W.quartic.property φ⟩⟩

/-- Subtract the parameter times the weight-two coordinate in the first relation. -/
def move (W : WeightedPair R) (a : R) : WeightedPair R where
  quadric := W.quadric - a • (⟨X (5 : Fin 6), isWeightedHomogeneous_X R coverWeights 5⟩ :
    weightedHomogeneousSubmodule R coverWeights 2)
  quartic := W.quartic

def pencil (W : WeightedPair R) : WeightedPair (Polynomial R) :=
  (W.map Polynomial.C).move Polynomial.X

theorem specialize_pencil (W : WeightedPair R) (a : R) :
    W.pencil.map (Polynomial.evalRingHom a) = W.move a := by
  have coeff : (Polynomial.evalRingHom a).comp Polynomial.C = RingHom.id R := RingHom.ext fun _ => Polynomial.eval_C
  apply ext_forms
  · change MvPolynomial.map _ (MvPolynomial.map _ W.quadric.val - Polynomial.X • MvPolynomial.X 5) =
      W.quadric.val - a • MvPolynomial.X 5
    simp [MvPolynomial.smul_eq_C_mul, MvPolynomial.map_map, coeff, MvPolynomial.map_id]
  · change MvPolynomial.map _ (MvPolynomial.map _ W.quartic.val) = W.quartic.val
    rw [MvPolynomial.map_map, coeff, MvPolynomial.map_id]

theorem move_zero (W : WeightedPair R) : W.move 0 = W := by
  apply ext_forms
  · simp [move]
  · rfl

end WeightedPair
end
end FanoThreefolds.PanelE.API20261208
