import Negativity.DegreeQCartierNormalized
import Negativity.ContractedCurve

/-! Provisional relative-nef interface using the genuine signed normalized
Cartier transition invariant on every contracted proper integral curve. The
sheaf-cocycle coefficient theorem is proved; final categorical line-bundle
packaging and semantic review remain before this is adopted in the locked
Negativity Lemma statement. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- A provisional nonvacuous relative-nef predicate: it explicitly requires
Q-Cartierness and nonnegative normalized signed degree on every integral
proper one-dimensional curve in every fiber, including non-closed fibers. -/
def IsNefOverProvisional
    {Y X : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) (D : QWeilDivisor Y) : Prop :=
  ∃ hD : IsQCartier D,
    ∀ C : ContractedCurve f,
      0 ≤ @qCartierAssociatedNormalizedDegree
        (X.residueField C.x) inferInstance Y C.C inferInstance
        inferInstance C.integral D hD C.i C.sC C.proper C.dimension_one

end Negativity
