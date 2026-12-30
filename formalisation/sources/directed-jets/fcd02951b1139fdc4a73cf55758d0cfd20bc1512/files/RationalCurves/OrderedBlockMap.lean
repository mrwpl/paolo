import RationalCurves.SectionFamilyInjection
import RationalCurves.LineCopies

/-! Direct sum in ordered coordinates. The fibre of the q-th
summand has one tensor line per ordered word of length m/q. -/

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
variable {C Z : Scheme.{u}} {L : C.Modules} [L.IsLineBundle] {k r : ℕ}
    (j : Z ⟶ (space L k r).left)

abbrev Index (k r : ℕ) := Σ q : Fin k, (Fin (size q) → Fin r)

abbrev common := (Scheme.Modules.pullback j).obj (twist L k r k.factorial)
abbrev base := (Scheme.Modules.pullback (j ≫ (space L k r).hom)).obj L

def summand (a : Index k r) := tensorPow (base j) (size a.1)

instance summand_line (a : Index k r) : (summand j a).IsLineBundle := by
  unfold summand base
  infer_instance

abbrev W := ⨁ summand j

def inclusion : dual (common j) ⟶ W j :=
  Arrows.bundle (common j) (summand j) (fun a => component a.1 a.2 j)

theorem injective : Mono (inclusion j) := by
  apply Arrows.injects
  intro z
  obtain ⟨q,i,hi⟩ := pure_nonvanish j z
  exact ⟨⟨q,fun _ => i⟩,hi⟩

theorem column (q : Fin k) (I : Fin (size q) → Fin r) :
    inclusion j ≫ biproduct.π (summand j) ⟨q,I⟩ =
      Arrows.coordinate (common j) (summand j ⟨q,I⟩) (component q I j) :=
  Arrows.bundle_proj _ _ _ _

end Block
end
end RationalCurves.Ambient
