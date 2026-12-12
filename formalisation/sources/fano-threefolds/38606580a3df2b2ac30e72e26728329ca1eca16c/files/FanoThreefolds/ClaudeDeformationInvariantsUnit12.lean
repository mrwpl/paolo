import FanoThreefolds.ClaudeDeformationInvariantsTarget
import FanoThreefolds.APIFanoVanishingProof
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.CohomologyComparison

/-!
# Unit 12: vanishing of positive-degree structure-sheaf cohomology in `Hgroup` form

The accepted theorem `fanoStructureSheafVanishingStatement_proved` gives `Hᵠ(X, 𝒪_X) = 0`,
`q > 0`, in the `cohomologyOverField` spelling. The line-bundle lifting lemmas for thickenings
(`FanoThreefolds.thickening_picard_obstruction_zero`) consume the `Hgroup` spelling; this unit
transports the vanishing through `isZero_cohomologyOverField_iff_isZero_hgroup`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
namespace FanoThreefolds.PanelF.Claude20261208
open FanoThreefolds.PanelF.API20261208

variable {k : Type u} [Field k]

theorem fanoMember_isZero_hgroup_unit [IsAlgClosed k] [CharZero k]
    {X : SchemeOverField k} (hX : FanoMember X) (q : ℕ) (hq : 0 < q) :
    IsZero (Hgroup X.obj.ringCatSheaf ⊤ q (SheafOfModules.unit X.obj.ringCatSheaf)) := by
  obtain ⟨v, sm, dim, ample⟩ := hX
  letI := v
  letI := sm
  have hs := FanoThreefolds.PanelG.API20261207.fanoStructureSheafVanishingStatement_proved
    k X.obj X.map dim ample q hq
  exact (isZero_cohomologyOverField_iff_isZero_hgroup k X.map _ q).1
    (ModuleCat.isZero_of_subsingleton _)

end FanoThreefolds.PanelF.Claude20261208
