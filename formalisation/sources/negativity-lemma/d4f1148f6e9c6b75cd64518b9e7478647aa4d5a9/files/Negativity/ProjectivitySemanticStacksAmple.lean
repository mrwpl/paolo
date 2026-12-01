import Negativity.Projectivity
import StacksFrontier.AlgebraicGeometry.ProperCoherenceWitness.ChowTwist

/-!
An affine-base case available from the already compiled Stacks library: a
closed immersion into a relative finite-dimensional projective space carries
a genuinely relatively ample invertible sheaf.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- A projective-space presentation over an affine base has an invertible
relatively ample sheaf and is proper. -/
theorem stacksHProjective_affine_exists_relativelyAmpleInvertible
    {Y X : Scheme.{u}} [IsAffine X] (f : Y ⟶ X)
    (hf : AlgebraicGeometry.IsProjectiveMorphism f) :
    IsProper f ∧
      ∃ L : Y.Modules, ∃ hL : Stacks.Ample.IsInvertibleModule Y L,
        letI : Stacks.Ample.IsInvertibleModule Y L := hL
        Stacks.RelativeAmple.IsRelativelyAmple f L := by
  exact ⟨AlgebraicGeometry.isProper_of_isProjectiveMorphism f hf,
    AlgebraicGeometry.ProperCoherenceWitness.exists_isRelativelyAmple_of_isProjectiveMorphism
      f hf⟩

end Negativity
