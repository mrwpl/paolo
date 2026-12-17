import FanoThreefolds.PanelEGenus

open AlgebraicGeometry CategoryTheory
universe u

namespace FanoThreefolds.PanelE.GenusBound

/-- The genus from the complete system of the actual anticanonical sheaf.
The volume identity is a conclusion of the genus bound. -/
noncomputable def anticanonicalGenus {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) : ℤ :=
  (Module.finrank k (globalSectionsOverField k s (sheafDual (canonicalBundle s))) : ℤ) - 2

/-- The ten values to be proved exhaustive for the numerical genus. -/
def allowed (g : ℤ) : Prop :=
  g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 ∨ g = 8 ∨
  g = 9 ∨ g = 10 ∨ g = 12

end FanoThreefolds.PanelE.GenusBound
