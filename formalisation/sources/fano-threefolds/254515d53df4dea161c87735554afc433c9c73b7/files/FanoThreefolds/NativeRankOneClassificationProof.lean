import FanoThreefolds.NativeRankOneClassificationEquivalence

open FanoThreefolds.PanelF.API20261208
open FanoThreefolds.PanelF.Claude20261208

universe u
namespace FanoThreefolds.PanelF.RankOneClassification

/-- On any representative the equivalence reads exactly its intrinsic label. -/
theorem classesEquivKeys_val_eq_iff {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (X : RankOneFano k) (a : ℤ × ℤ) :
    (classesEquivKeys k (classOf X)).val = a ↔ HasNumericalLabel X.val 1 a.1 a.2 :=
  keyOf_val_eq_iff X a

variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]

/-- Every inverse image has a representative over K with the indicated
index and primitive degree. -/
theorem classesEquivKeys_symm_representative (a : Key) :
    ∃ X : RankOneFano K, classOf X = (classesEquivKeys K).symm a ∧
      HasNumericalLabel X.val 1 a.val.1 a.val.2 := by
  obtain ⟨X, hx, label⟩ := key_realized K a
  have image : classesEquivKeys K (classOf X) = a := hx
  exact ⟨X, (classesEquivKeys K).injective
    (image.trans ((classesEquivKeys K).apply_symm_apply a).symm), label⟩

theorem finite_classes : Finite (Classes K) :=
  Finite.of_equiv Key (classesEquivKeys K).symm

/-- Count geometric classes by transferring the finite list along the
proved equivalence. -/
theorem card_classes : Nat.card (Classes K) = 17 := by
  calc
    Nat.card (Classes K) = Nat.card Key := Nat.card_congr (classesEquivKeys K)
    _ = rankOneKeys.card := Nat.card_eq_finsetCard rankOneKeys
    _ = 17 := rankOneKeys_card

theorem classifiedOver : ClassifiedOver K :=
  ⟨classOf_eq_iff, ⟨classesEquivKeys K, classesEquivKeys_val_eq_iff,
    classesEquivKeys_symm_representative K⟩, finite_classes K, card_classes K⟩

/-- The classification and count for complex rank-one Fano threefolds. -/
theorem complex_classification : ClassifiedOver ℂ := classifiedOver ℂ

theorem complex_card_classes : Nat.card (Classes ℂ) = 17 := card_classes ℂ

/-- The original-field theorem at arbitrary universe and its complex specialization. -/
theorem rankOneClassificationStatement_proved : RankOneClassificationStatement.{u} :=
  ⟨classifiedOver, complex_classification⟩

end FanoThreefolds.PanelF.RankOneClassification
