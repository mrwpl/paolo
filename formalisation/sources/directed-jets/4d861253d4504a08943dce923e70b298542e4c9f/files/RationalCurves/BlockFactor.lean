import RationalCurves.RadialPowers
import RationalCurves.BlockPrimeTest

/-! The factored map has one component in the same twist for
each weight. Here it is written in ordered tensor coordinates. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TopologicalSpace Opposite
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u v
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3600

open ProjectiveFactorEquationVanishes
namespace Block
variable {C Z : Scheme.{u}} {L : C.Modules} [L.IsLineBundle] {k N : ℕ}
    (j : Z ⟶ (space L k (N+1)).left)
    (s : Fin (N+1) → Γ((Scheme.Modules.pullback (j ≫ (space L k (N+1)).hom)).obj L,⊤))

def seed (q : Fin k) := monomialOn _ ⊤ s (size q)

def AllRadial : Prop :=
  ∀ q, Radial.Aligned (seed j s q) (fun I => component q I j)

theorem trivial_factor (hs : Radial.Spans s) (hr : AllRadial j s) :
    ∃ t : Fin k → Γ((Scheme.Modules.pullback j).obj (twist L k (N+1) k.factorial),⊤),
      ∀ q I, component q I j = moduleTensorSection (t q) (seed j s q I) := by
  choose t ht using fun q : Fin k =>
    Radial.tensor_factor s (size q) hs (T := (Scheme.Modules.pullback j).obj
      (twist L k (N+1) k.factorial)) (fun I => component q I j) (hr q)
  exact ⟨t,ht⟩

end Block
end
end RationalCurves.Ambient
