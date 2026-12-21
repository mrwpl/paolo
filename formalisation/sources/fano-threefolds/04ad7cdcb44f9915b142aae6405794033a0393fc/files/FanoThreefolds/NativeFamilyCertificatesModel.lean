import FanoThreefolds.NativeDeformationDistinctLabelsTarget

open FanoThreefolds.PanelF.API20261208
open FanoThreefolds.PanelF.Claude20261208

universe u
namespace FanoThreefolds.PanelF.FamilyCertificates

variable {k : Type u} [Field k]

/-- The input remembers the scheme and its map to the spectrum of the
original field. The rank is numerical. -/
def Intrinsic (X : SchemeOverField k) : Prop :=
  FanoMember X ∧ HasPicardNumber X 1

/-- The key records the exact integral index r and degree d on this very
threefold, with anticanonical cube r³d. -/
def MemberAt (X : SchemeOverField k) (a : ℤ × ℤ) : Prop :=
  FanoMember X ∧ HasNumericalLabel X 1 a.1 a.2

/-- Every member represents the entire fibre of the key. In the forward
direction the other endpoint is an arbitrary scheme over the same field. -/
def SingleClass (K : Type u) [Field K] (a : ℤ × ℤ) : Prop :=
  (∃ X : SchemeOverField K, MemberAt X a) ∧
  ∀ X Z : SchemeOverField K, MemberAt X a →
    (DeformationEquivalent X Z ↔ MemberAt Z a)

end FanoThreefolds.PanelF.FamilyCertificates
