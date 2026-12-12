import FanoThreefolds.NativeGenusNineConstructionExchange
import FanoThreefolds.NativeGenusNineExistenceTarget
import FanoThreefolds.APIGenusEightConstructionUnit18

open MvPolynomial Stacks.ProjectiveChart
open FanoThreefolds.PanelE.API20261208.GenusEight.Jets (Full)
universe u
namespace FanoThreefolds.PanelE.GenusNine.Existence
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

def primitiveRow {k : Type u} [Field k] (m : Fin 3 → Bool) (l : Form k) :
    MvPolynomial LinearAmbient.Vars.{u} k :=
  LinearAmbient.exchange m (dehomCoeff k (Transversal.chartIndex m) l.val)

def regularTuple {k : Type u} [Field k] {n : ℕ} (L : Fin n → Form k) : Prop :=
  ∀ m : Fin 3 → Bool, Full (primitiveRow m ∘ L)

end
end FanoThreefolds.PanelE.GenusNine.Existence
