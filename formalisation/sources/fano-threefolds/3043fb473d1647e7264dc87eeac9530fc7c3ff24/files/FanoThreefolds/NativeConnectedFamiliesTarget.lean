import FanoThreefolds.NativeConnectedFamiliesModel

open FanoThreefolds.PanelF.Claude20261208
universe u
namespace FanoThreefolds.PanelF.ConnectedFamilies

/-- One actual deformation class within each supplied branch over the original
field. The numerical coordinates give exact index r and volume r³d. -/
def ConnectedFamiliesStatement : Prop :=
  rankOneKeys.card = 17 ∧
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    Branch k 4 1 ProjectiveModel ∧
    Branch k 3 2 QuadricModel ∧
    Branch k 2 1 DegreeOne ∧
    Branch k 2 2 DegreeTwo ∧
    Branch k 2 3 DegreeThree ∧
    Branch k 2 4 DegreeFour ∧
    Branch k 2 5 DegreeFive ∧
    Branch k 1 2 GenusTwo ∧
    Branch k 1 4 GenusThree ∧
    Branch k 1 6 GenusFour ∧
    Branch k 1 8 GenusFive ∧
    Branch k 1 10 GenusSix ∧
    Branch k 1 12 GenusSeven ∧
    Branch k 1 14 GenusEight ∧
    Branch k 1 16 GenusNine ∧
    Branch k 1 18 GenusTen ∧
    Branch k 1 22 GenusTwelve

end FanoThreefolds.PanelF.ConnectedFamilies
