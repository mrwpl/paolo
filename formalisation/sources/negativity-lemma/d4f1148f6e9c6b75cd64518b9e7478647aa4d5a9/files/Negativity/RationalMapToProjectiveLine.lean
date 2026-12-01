import Negativity.ProjectiveChartMap

/-! The two honest open-chart morphisms associated to a rational function
on an integral curve. Their sections satisfy the reciprocal transition
equation. Gluing the morphisms and comparing weighted fibers remain open. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

def baseRingHomOnOpen {k : Type u} [Field k]
    {C : Scheme.{u}} (sC : C ⟶ Spec (.of k)) (U : C.Opens) :
    k →+* Γ(U.toScheme, ⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ (U.ι ≫ sC).appTop).hom

/-- The projective-line chart `[1:f]` on the open where `f` is regular. -/
def rationalFirstChartMap {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C]
    (sC : C ⟶ Spec (.of k)) (f : C.functionField) :
    (rationalRegularLocus C f).toScheme ⟶ projectiveLine k :=
  projectiveChartMap _ (baseRingHomOnOpen sC (rationalRegularLocus C f))
    ((rationalRegularLocus C f).topIso.inv (rationalRegularSection C f))

/-- The projective-line chart `[f⁻¹:1]` on the open where `f⁻¹` is regular. -/
def rationalSecondChartMap {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C]
    (sC : C ⟶ Spec (.of k)) (f : C.functionField) :
    (rationalRegularLocus C f⁻¹).toScheme ⟶ projectiveLine k :=
  projectiveReverseChartMap _
    (baseRingHomOnOpen sC (rationalRegularLocus C f⁻¹))
    ((rationalRegularLocus C f⁻¹).topIso.inv (rationalRegularSection C f⁻¹))

end Negativity
