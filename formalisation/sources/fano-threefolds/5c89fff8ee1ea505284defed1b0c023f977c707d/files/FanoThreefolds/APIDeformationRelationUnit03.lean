import FanoThreefolds.APIDeformationRelationUnit01
import FanoThreefolds.APIGenusThreeDeformationProof

open AlgebraicGeometry CategoryTheory

universe u
namespace FanoThreefolds.PanelF.API20261208

theorem deformation_genus_three {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] :
    GenusThreeApplication k := by
  intro X s proj sm dim volume
  obtain ⟨B, Y, b, f, p, q, _, conn, _, ft, qc, sep, _, smooth, proper, hp, hq, _,
      fiberIso, quartic, members⟩ :=
    PanelE.API20261208.genusThreeDeformationStatement_proved k X s dim volume
  let D : FanoFamily B b := {
    total := Y
    f := f
    smooth := smooth
    proper := proper
    fano := by
      intro r hr
      obtain ⟨v, smoothFiber, dimFiber, atVolume⟩ := members r hr
      exact ⟨v, smoothFiber, dimFiber, atVolume.1⟩ }
  refine ⟨fiberObject f q, quartic, members q hq, deformation_family_membership _ _ ?_⟩
  exact ⟨B, b, D, p, q, conn, ft, qc, sep, hp, hq, fiberIso, overIso_refl _⟩

end FanoThreefolds.PanelF.API20261208
