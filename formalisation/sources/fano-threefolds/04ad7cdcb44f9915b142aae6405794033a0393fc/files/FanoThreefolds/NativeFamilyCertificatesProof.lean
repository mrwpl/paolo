import FanoThreefolds.NativeFamilyCertificatesRecognition
import FanoThreefolds.NativeAllLabelsExistenceProof
import FanoThreefolds.ClaudeDeformationInvariantsProof

open FanoThreefolds.PanelF.API20261208
open FanoThreefolds.PanelF.Claude20261208

universe u
namespace FanoThreefolds.PanelF.FamilyCertificates

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- Recognition produces some branch. Its numerical invariants force it
to be the one specified by any actual label of X. -/
theorem supplied_of_member {X : SchemeOverField k} {a : ℤ × ℤ}
    (h : MemberAt X a) : SuppliedAt k a X := by
  obtain ⟨b, hb, pres⟩ := recognized X ⟨h.1, h.2.1⟩
  have eq : a = b :=
    key_unique (a := a) (b := b) h.2 (memberAt_of_supplied hb pres).2
  subst b
  exact pres

/-- Existence gives the member. Invariance along a geometric chain works
even when Z is initially arbitrary. For the converse, recognize both
members on the same branch and use its geometric comparison. -/
theorem singleClass_of_key (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (a : ℤ × ℤ) (ha : a ∈ rankOneKeys) : SingleClass K a := by
  constructor
  · obtain ⟨_, _, _, _, realizes⟩ := AllLabelsExistence.allLabelsExistenceStatement_proved.2.2 K
    obtain ⟨X, member⟩ := realizes a ha
    exact ⟨X, member.2⟩
  · intro X Z hx
    constructor
    · intro chain
      obtain ⟨fano, _, _, _, _, labels⟩ := deformationInvariantsStatement_proved K X Z hx.1 chain
      exact ⟨fano, (labels 1 a.1 a.2).mp hx.2⟩
    · intro hz
      exact (branchAt K ha).2.2 X Z
        (supplied_of_member hx) (supplied_of_member hz)

/-- No restriction on the competing integer pair is required. -/
theorem intrinsic_key (X : SchemeOverField k) (h : Intrinsic X) :
    ∃ a ∈ rankOneKeys, HasNumericalLabel X 1 a.1 a.2 ∧
      ∀ b : ℤ × ℤ, HasNumericalLabel X 1 b.1 b.2 → b = a := by
  obtain ⟨a, ha, pres⟩ := recognized X h
  have label := (memberAt_of_supplied ha pres).2
  exact ⟨a, ha, label, fun b hb => key_unique (a := b) (b := a) hb label⟩

/-- Intrinsic family certificates for the original geometric relation. -/
theorem familyCertificatesStatement_proved : FamilyCertificatesStatement.{u} := by
  refine ⟨rankOneKeys_card, ?_⟩
  intro K _ _ _
  refine ⟨singleClass_of_key K, fun X => intrinsic_key X, ?_⟩
  intro X Z hx hz
  constructor
  · intro chain
    obtain ⟨a, ha, label, _⟩ := intrinsic_key X hx
    have member := ((singleClass_of_key K a ha).2 X Z ⟨hx.1, label⟩).mp chain
    exact ⟨a, ha, label, member.2⟩
  · rintro ⟨a, ha, left, right⟩
    exact ((singleClass_of_key K a ha).2 X Z ⟨hx.1, left⟩).mpr ⟨hz.1, right⟩

end FanoThreefolds.PanelF.FamilyCertificates
