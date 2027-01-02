import RationalCurves.RadialInjection
import RationalCurves.PositiveTrivialObstruction

/-! The inverse twist has positive degree. Some minor of the
ordered block tensors against the seed tensors is nonzero, and
remains nonzero on restriction to any nonempty open. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open CategoryTheory.MonoidalCategory CategoryTheory.Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3600

namespace Block
open CurveDegree
variable {K : Type u} [Field K] (R : AlgebraicGeometry.Proj.SchemeOver K)
    [IsIntegral R.scheme] [IsNoetherian R.scheme] [IsProper R.toBase]
    (hR : topologicalKrullDim R.scheme ≤ 1)
    {C : Scheme.{u}} {L : C.Modules} [L.IsLineBundle] {k N : ℕ}

section
variable {Z : Scheme.{u}} (j : Z ⟶ (space L k (N+1)).left) (s : Fin (N+1) → Γ(base j,⊤))

abbrev doubleLine (q : Fin k) := moduleTensor (line q j) (tensorPow (base j) (size q))

def cross (q : Fin k) (I J : Fin (size q) → Fin (N+1)) : Γ(doubleLine j q,⊤) :=
  moduleTensorSection (component q I j) (seed j s q J) -
    moduleTensorSection (component q J j) (seed j s q I)

end

variable (j : R.scheme ⟶ (space L k (N+1)).left) (s : Fin (N+1) → Γ(base j,⊤))

theorem nonradial (hn : deg R hR (common j) < 0)
    (hs : Radial.Spans s) :
    ¬ AllRadial j s := by
  intro hr
  obtain ⟨f,hf,-⟩ := factor_arrow j s hs hr
  exact hn.not_ge (Arrows.obstruction R hR (common j) k f)

theorem nonzero_minor (hn : deg R hR (common j) < 0)
    (hs : Radial.Spans s) :
    ∃ (q : Fin k) (I J : Fin (size q) → Fin (N+1)),
      ∀ U : R.scheme.Opens, Nonempty U →
        (doubleLine j q).res (le_top : U ≤ ⊤) (cross j s q I J) ≠ 0 := by
  have h := nonradial R hR j s hn hs
  unfold AllRadial Radial.Aligned at h
  obtain ⟨q,h⟩ := not_forall.mp h
  obtain ⟨I,h⟩ := not_forall.mp h
  obtain ⟨J,h⟩ := not_forall.mp h
  refine ⟨q,I,J,fun U hU e => ?_⟩
  have h0 : (doubleLine j q).res (le_top : U ≤ ⊤) (cross j s q I J) =
      (doubleLine j q).res le_top 0 := e.trans (map_zero ((doubleLine j q).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom).symm
  exact h (sub_eq_zero.mp (DirectImage.line_injective (doubleLine j q) le_top hU h0))

end Block
end
end RationalCurves.Ambient
