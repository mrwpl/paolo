import DelPezzo.VanishingProposal
import StacksFrontier.AlgebraicGeometry.Duality.CohomologyHypercohomology
import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.CohomologyBridge
import StacksFrontier.AlgebraicGeometry.EulerCharAdditivity.Basic

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped Stacks.SmallDerivedModel

universe u

namespace DelPezzo

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))

/-- A convention comparison only: no del Pezzo vanishing is used or proved. -/
theorem cohomology_subsingleton_iff_derived (F : X.Modules) (n : ℕ) :
    Subsingleton (AlgebraicGeometry.cohomologyOverField k sX F n) ↔
      Subsingleton (Stacks.Duality.derivedCohomologyOverField sX
        ((DerivedCategory.singleFunctor X.Modules 0).obj F) (n : ℤ)) :=
  (Stacks.Duality.cohomologyOverFieldLinearEquivDerivedCohomologyOverField k sX F n).toEquiv.subsingleton_congr

/-- Classical derived global sections agree with the conventional sheaf Hgroup. -/
theorem cohomology_subsingleton_iff_hgroup (F : X.Modules) (n : ℕ) :
    Subsingleton (AlgebraicGeometry.cohomologyOverField k sX F n) ↔
      Subsingleton (Hgroup X.ringCatSheaf ⊤ n F) :=
  (AlgebraicGeometry.cohomologyOverFieldAddEquivHgroup k sX F n).toEquiv.subsingleton_congr

/-- Degree-zero cohomology vanishes exactly when every actual global section is zero. -/
theorem cohomology_zero_subsingleton_iff_sections (F : X.Modules) :
    Subsingleton (AlgebraicGeometry.cohomologyOverField k sX F 0) ↔
      Subsingleton (F.val.obj (Opposite.op (⊤ : X.Opens))) :=
  (AlgebraicGeometry.cohomologyOverFieldZeroIsoSections k sX F).toLinearEquiv.toEquiv.subsingleton_congr

end DelPezzo
