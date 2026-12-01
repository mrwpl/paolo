import Negativity.DegreeSemanticQCartierRatio
import Negativity.DegreeSemanticSingularCartierIdentity

/-! On a singular proper integral curve, intrinsic Q-Cartier degree agrees
with the ordinary residue-weighted Q-Weil degree. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem qCartierAssociatedNormalizedDegree_id_eq_weilDegree
    {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (D : QWeilDivisor C) (hD : IsQCartier D)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1) :
    qCartierAssociatedNormalizedDegree D hD (𝟙 C) sC hC =
      curveWeilDegree sC D := by
  unfold qCartierAssociatedNormalizedDegree
  let n := Classical.choose hD
  have hn : 0 < n := (Classical.choose_spec hD).1
  let P : CartierPresentation (n • D) :=
    Classical.choice (Classical.choose_spec hD).2
  change P.associatedNormalizedDegree (𝟙 C) sC hC / (n : ℚ) =
    curveWeilDegree sC D
  rw [P.associatedNormalizedDegree_id_eq_weilDegree_singular hC sC]
  exact curveWeilDegree_div_multiple sC n hn D

theorem qCartierAssociatedNormalizedDegree_id_nonneg_of_effective
    {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (D : QWeilDivisor C) (hD : IsQCartier D)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1) (heff : Effective D) :
    0 ≤ qCartierAssociatedNormalizedDegree D hD (𝟙 C) sC hC := by
  rw [qCartierAssociatedNormalizedDegree_id_eq_weilDegree D hD sC hC]
  exact curveWeilDegree_nonneg_of_effective sC D heff

end Negativity
