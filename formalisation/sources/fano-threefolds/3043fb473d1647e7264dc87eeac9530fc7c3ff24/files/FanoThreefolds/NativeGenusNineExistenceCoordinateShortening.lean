import FanoThreefolds.NativeGenusNineExistenceRegular
import FanoThreefolds.NativeGenusNineExistenceTestRows
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HypersurfaceSmooth

open MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelE.API20261208.GenusEight.Jets (Full shorter)
universe u
namespace FanoThreefolds.PanelE.GenusNine.Existence
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

variable {k : Type u} [Field k]

private def coordinates (k : Type u) [Field k] (j : Fin 14) : Form k :=
  ⟨X j, isHomogeneous_X k j⟩

private theorem independentCoordinates (k : Type u) [Field k] :
    LinearIndependent k (coordinates k) :=
  LinearIndependent.of_comp (polyGrading k 13 1).subtype (MvPolynomial.linearIndependent_X (Fin 14) k)

private theorem regularCoordinates (k : Type u) [Field k] : regularTuple (coordinates k) := by
  intro m x vanish
  let t := Transversal.chartIndex m
  have oneRow : primitiveRow m (coordinates k t) = 1 := by
    change LinearAmbient.exchange m (dehomCoeff k t (X t)) = 1
    rw [dehomCoeff_X_self, map_one]
  have bad : eval x (primitiveRow m (coordinates k t)) = 0 := vanish t
  rw [oneRow, map_one] at bad
  exact (one_ne_zero bad).elim

private def rowMap (k : Type u) [Field k] (m : Fin 3 → Bool) :
    Form k →ₗ[k] MvPolynomial LinearAmbient.Vars.{u} k :=
  (LinearAmbient.exchange m).toLinearMap.comp
    ((aeval (fun v => (finSuccEquiv' (Transversal.chartIndex m) v).elim 1 (X (R := k))) :
      MvPolynomial (Fin 14) k →ₐ[k] MvPolynomial (Fin 13) k).toLinearMap.comp (polyGrading k 13 1).subtype)

private theorem rowMap_comp {n : ℕ} (L : Fin n → Form k) (m : Fin 3 → Bool) :
    rowMap k m ∘ L = primitiveRow m ∘ L := by
  funext i
  change LinearAmbient.exchange m _ =
    LinearAmbient.exchange m (dehomCoeff k (Transversal.chartIndex m) (L i).val)
  rw [dehomCoeff_eq_aeval] <;> rfl

private theorem shorten_coordinates_once [CharZero k] {n : ℕ} (L : Fin (n+1) → Form k)
    (lin : LinearIndependent k L) (reg : regularTuple L) :
    ∃ s : Fin n → k, LinearIndependent k (shorter L s) ∧ regularTuple (shorter L s) := by
  have full (m : Fin 3 → Bool) : Full (rowMap k m ∘ L) :=
    (congrArg Full (rowMap_comp L m)).mpr (reg m)
  obtain ⟨s, next, ind⟩ := shorten_projected_regular (fun _ : Fin 3 → Bool => LinearAmbient.Vars.{u})
    (rowMap k) (LinearMap.id : Form k →ₗ[k] Form k) L full lin
  exact ⟨s, ind, fun m => (congrArg Full (rowMap_comp (shorter L s) m)).mp (next m)⟩

private theorem shorten_to_three [CharZero k] (d : ℕ) :
    ∀ L : Fin (d+3) → Form k, LinearIndependent k L → regularTuple L →
      ∃ T : Fin 3 → Form k, LinearIndependent k T ∧ regularTuple T := by
  induction d with
  | zero => exact fun L h r => ⟨L, h, r⟩
  | succ d ih =>
    intro L h r
    obtain ⟨s, h', r'⟩ := shorten_coordinates_once (n := d+3) L h r
    exact ih (shorter L s) h' r'

/-- Three independent original-field equations with full Jacobian rank at every common
zero in each of the eight actual primitive charts. -/
theorem exists_regular_independent_coordinates (k : Type u) [Field k] [CharZero k] :
    ∃ L : Fin 3 → Form k, LinearIndependent k L ∧ regularTuple L :=
  shorten_to_three 11 (coordinates k) (independentCoordinates k) (regularCoordinates k)

end
end FanoThreefolds.PanelE.GenusNine.Existence
