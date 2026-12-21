import FanoThreefolds.NativeRankOneClassificationTarget
import FanoThreefolds.NativeFamilyCertificatesProof

open FanoThreefolds.PanelF.API20261208
open FanoThreefolds.PanelF.Claude20261208

universe u
namespace FanoThreefolds.PanelF.RankOneClassification

variable {k : Type u} [Field k]

/-- Equality of classes is precisely the original geometric chain relation.
Only the endpoints of the chain have been restricted to rank one. -/
theorem classOf_eq_iff (X Y : RankOneFano k) :
    classOf X = classOf Y ↔ DeformationEquivalent X.val Y.val :=
  ⟨fun h => Quotient.exact (s := geometricSetoid k) (a := X) (b := Y) h,
   fun h => Quotient.sound (s := geometricSetoid k) (a := X) (b := Y) h⟩

variable [IsAlgClosed k] [CharZero k]

/-- Read the unique integral index and primitive degree on this threefold. -/
noncomputable def keyOf (X : RankOneFano k) : Key :=
  let cert := FamilyCertificates.intrinsic_key X.val X.property
  ⟨cert.choose, cert.choose_spec.1⟩

/-- The competing pair can be any integer pair, even outside the list. -/
theorem keyOf_val_eq_iff (X : RankOneFano k) (a : ℤ × ℤ) :
    (keyOf X).val = a ↔ HasNumericalLabel X.val 1 a.1 a.2 := by
  have cert := FamilyCertificates.intrinsic_key X.val X.property
  constructor
  · intro h
    rw [← h]
    exact cert.choose_spec.2.1
  · intro ha
    exact (cert.choose_spec.2.2 a ha).symm

/-- The family certificates give both directions before taking a quotient. -/
theorem keyOf_eq_iff_chain (X Y : RankOneFano k) :
    keyOf X = keyOf Y ↔ DeformationEquivalent X.val Y.val := by
  have compare := (FamilyCertificates.familyCertificatesStatement_proved.2 k).2.2
    X.val Y.val X.property Y.property
  constructor
  · intro h
    exact compare.mpr ⟨(keyOf X).val, (keyOf X).property,
      (keyOf_val_eq_iff X _).mp rfl,
      (keyOf_val_eq_iff Y _).mp (congrArg Subtype.val h.symm)⟩
  · intro h
    obtain ⟨a, _, hx, hy⟩ := compare.mp h
    exact Subtype.ext (((keyOf_val_eq_iff X a).mpr hx).trans
      ((keyOf_val_eq_iff Y a).mpr hy).symm)

/-- Descend the actual label along the geometric quotient. -/
noncomputable def classKey : Classes k → Key :=
  Quotient.lift (s := geometricSetoid k) keyOf
    (fun X Y h => (keyOf_eq_iff_chain X Y).mpr h)

theorem classKey_injective : Function.Injective (classKey (k := k)) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro X Y h
  exact (classOf_eq_iff X Y).mpr ((keyOf_eq_iff_chain X Y).mp h)

/-- A representative for every key exists over the original field. -/
theorem key_realized (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (a : Key) :
    ∃ X : RankOneFano K, keyOf X = a ∧ HasNumericalLabel X.val 1 a.val.1 a.val.2 := by
  obtain ⟨S, member⟩ := (FamilyCertificates.singleClass_of_key K a.val a.property).1
  let X : RankOneFano K := ⟨S, member.1, member.2.1⟩
  exact ⟨X, Subtype.ext ((keyOf_val_eq_iff X a.val).mpr member.2), member.2⟩

theorem classKey_surjective : Function.Surjective (classKey (k := k)) := by
  intro a
  obtain ⟨X, hx, _⟩ := key_realized k a
  exact ⟨classOf X, hx⟩

/-- The classification map on geometric deformation classes over K. -/
noncomputable def classesEquivKeys (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    Classes K ≃ Key :=
  Equiv.ofBijective (classKey (k := K)) ⟨classKey_injective, classKey_surjective⟩

end FanoThreefolds.PanelF.RankOneClassification
