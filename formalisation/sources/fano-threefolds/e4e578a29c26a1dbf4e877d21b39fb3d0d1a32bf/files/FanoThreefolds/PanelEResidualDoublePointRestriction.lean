import FanoThreefolds.PanelEResidualProductGeometry

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace FanoThreefolds.PanelE

/-- Restrict the original line by the composite to a reduced centre. -/
theorem doublePointCentre_sections_on_composite {X Y Q : Scheme.{u}} [IsReduced Q]
    (f : Y ⟶ X) [IsIso f.c] (i : Q ⟶ Y) (A : X.Modules)
    [Stacks.Ample.IsInvertibleModule X A]
    (inside : Set.range (i ≫ f) ⊆ ((fixedCompleteBaseIdeal A).support : Set X))
    (L : Y.Modules) (e : L ≅ (Scheme.Modules.pullback f).obj A)
    (onto : Function.Surjective
      (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app L).val.app (op ⊤))) :
    Subsingleton Γ((Scheme.Modules.pullback (i ≫ f)).obj A, ⊤) := by
  have iterated : Subsingleton Γ((Scheme.Modules.pullback i).obj
      ((Scheme.Modules.pullback f).obj A), ⊤) :=
    residualCentre_sections_subsingleton_of_unit f i A inside L e onto
  exact (sectionsLinearEquivOfIso ((Scheme.Modules.pullbackComp i f).app A) ⊤).toEquiv.subsingleton_congr.mp
    iterated

end FanoThreefolds.PanelE
