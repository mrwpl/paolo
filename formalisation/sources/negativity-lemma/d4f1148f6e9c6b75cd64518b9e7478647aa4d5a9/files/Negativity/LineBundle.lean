import Negativity.ContractedCurve
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

/-!
An invertible sheaf is locally isomorphic to the structure sheaf as a module.
The sheaf-level pullback is already available in Mathlib, but degree on proper
curves and the association with Cartier divisors remain to be developed.
-/

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- A sheaf of modules locally free of rank one. -/
def IsLineBundle {X : Scheme.{u}} (M : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty (((Scheme.Modules.restrictFunctor U.ι).obj M) ≅
      SheafOfModules.unit U.toScheme.ringCatSheaf)

/-- An invertible sheaf, retaining its underlying sheaf of modules. -/
structure LineBundle (X : Scheme.{u}) where
  carrier : X.Modules
  isLineBundle : IsLineBundle carrier

/-- The underlying sheaf of the pullback of an invertible sheaf. The proof that
it remains locally free of rank one is an outstanding interface lemma. -/
noncomputable def LineBundle.pullbackCarrier {X Y : Scheme.{u}} (f : X ⟶ Y)
    (L : LineBundle Y) : X.Modules :=
  (Scheme.Modules.pullback f).obj L.carrier

end Negativity
