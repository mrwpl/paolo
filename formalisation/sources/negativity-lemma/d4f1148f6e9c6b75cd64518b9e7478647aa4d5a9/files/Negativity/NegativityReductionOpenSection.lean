import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Properties

/-! A nonempty open section of a separated morphism from an integral scheme
fills the entire source. The section is closed by separatedness and dense
because its image is a nonempty open in an integral scheme. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set

namespace Negativity

universe u

theorem open_section_eq_top_of_integral
    {Z T : Scheme.{u}} [IsIntegral Z]
    (g : Z ⟶ T) [IsSeparated g]
    (W : Z.Opens) [Nonempty W]
    [IsIso (W.ι ≫ g)] : W = ⊤ := by
  haveI : IsClosedImmersion W.ι := IsClosedImmersion.of_comp W.ι g
  have hclosed : IsClosed (W.carrier : Set Z) := by
    simpa using (W.ι.isClosedEmbedding.isClosed_range)
  have hdense : Dense (W.carrier : Set Z) :=
    W.isOpen.dense ⟨(Nonempty.some ‹Nonempty W›).1,
      (Nonempty.some ‹Nonempty W›).2⟩
  apply SetLike.coe_injective
  change (W.carrier : Set Z) = Set.univ
  calc
    W.carrier = closure W.carrier := hclosed.closure_eq.symm
    _ = Set.univ := dense_iff_closure_eq.mp hdense

end Negativity
