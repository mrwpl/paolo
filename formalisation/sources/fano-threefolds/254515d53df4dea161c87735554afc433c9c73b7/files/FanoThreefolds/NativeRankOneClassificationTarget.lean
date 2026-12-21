import FanoThreefolds.NativeRankOneClassificationModel

open FanoThreefolds.PanelF.API20261208
open FanoThreefolds.PanelF.Claude20261208

universe u
namespace FanoThreefolds.PanelF.RankOneClassification

/-- The bijection reads the actual numerical label on every representative.
Its inverse takes each key to a class represented over the same field. -/
def ClassifiedOver (k : Type u) [Field k] : Prop :=
  (∀ X Y : RankOneFano k,
    classOf X = classOf Y ↔ DeformationEquivalent X.val Y.val) ∧
  (∃ e : Classes k ≃ Key,
    (∀ (X : RankOneFano k) (a : ℤ × ℤ),
      (e (classOf X)).val = a ↔ HasNumericalLabel X.val 1 a.1 a.2) ∧
    ∀ a : Key, ∃ X : RankOneFano k,
      classOf X = e.symm a ∧ HasNumericalLabel X.val 1 a.val.1 a.val.2) ∧
  Finite (Classes k) ∧ Nat.card (Classes k) = 17

/-- Seventeen geometric deformation classes over each original algebraically
closed field of characteristic zero, including the complex case. -/
def RankOneClassificationStatement : Prop :=
  (∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k], ClassifiedOver k) ∧
  ClassifiedOver ℂ

end FanoThreefolds.PanelF.RankOneClassification
