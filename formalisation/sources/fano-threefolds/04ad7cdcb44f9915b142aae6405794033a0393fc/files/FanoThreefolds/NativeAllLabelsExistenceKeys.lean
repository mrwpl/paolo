import FanoThreefolds.NativeAllLabelsExistenceTarget

open AlgebraicGeometry CategoryTheory
open FanoThreefolds.PanelF.API20261208
open FanoThreefolds.PanelF.Claude20261208
universe u
namespace FanoThreefolds.PanelF.AllLabelsExistence

private def Occurs (k : Type u) [Field k] (r d : ℤ) : Prop :=
  ∃ X : SchemeOverField k, Realizes X.map r d

variable {k : Type u} [Field k]

private theorem occurs_of_realizes {X : Scheme.{u}} {s : X ⟶ Spec (.of k)}
    {r d : ℤ} (h : Realizes s r d) : Occurs k r d :=
  ⟨⟨X,s⟩,h⟩

private theorem highKeys (h : HighIndexModels k) : Occurs k 4 1 ∧ Occurs k 3 2 := by
  obtain ⟨p,⟨_,_,q⟩⟩ := h
  exact ⟨occurs_of_realizes p, occurs_of_realizes q⟩

private theorem indexTwoKeys (h : IndexTwoModels k) :
    Occurs k 2 1 ∧ Occurs k 2 2 ∧ Occurs k 2 3 ∧ Occurs k 2 4 ∧ Occurs k 2 5 := by
  obtain ⟨⟨_,_,a⟩,⟨_,_,_,b⟩,⟨_,_,c⟩,⟨_,_,_,d⟩,⟨_,_,e⟩⟩ := h
  exact ⟨occurs_of_realizes a, occurs_of_realizes b, occurs_of_realizes c,
    occurs_of_realizes d, occurs_of_realizes e⟩

private theorem lowerKeys (h : GeneraTwoToSix k) :
    Occurs k 1 2 ∧ Occurs k 1 4 ∧ Occurs k 1 6 ∧ Occurs k 1 8 ∧ Occurs k 1 10 := by
  obtain ⟨⟨_,_,_,a⟩,⟨_,_,b⟩,⟨_,_,_,c⟩,⟨_,_,_,_,d⟩,⟨_,_,_,e⟩⟩ := h
  exact ⟨occurs_of_realizes a, occurs_of_realizes b, occurs_of_realizes c,
    occurs_of_realizes d, occurs_of_realizes e⟩

private theorem upperKeys (h : GeneraSevenToTwelve k) :
    Occurs k 1 12 ∧ Occurs k 1 14 ∧ Occurs k 1 16 ∧ Occurs k 1 18 ∧ Occurs k 1 22 := by
  obtain ⟨⟨_,_,a⟩,⟨_,_,b⟩,⟨_,_,c⟩,⟨_,_,d⟩,⟨_,_,e⟩⟩ := h
  exact ⟨occurs_of_realizes a, occurs_of_realizes b, occurs_of_realizes c,
    occurs_of_realizes d, occurs_of_realizes e⟩

/-- Each entry of the numerical list is witnessed by one of the supplied models. -/
theorem realizes_keys (hi : HighIndexModels k) (two : IndexTwoModels k)
    (lo : GeneraTwoToSix k) (up : GeneraSevenToTwelve k) :
    ∀ a ∈ rankOneKeys, ∃ X : SchemeOverField k, Realizes X.map a.1 a.2 := by
  obtain ⟨p,q⟩ := highKeys hi
  obtain ⟨d1,d2,d3,d4,d5⟩ := indexTwoKeys two
  obtain ⟨g2,g3,g4,g5,g6⟩ := lowerKeys lo
  obtain ⟨g7,g8,g9,g10,g12⟩ := upperKeys up
  intro a ha
  change Occurs k a.1 a.2
  simp only [rankOneKeys, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p
  · exact q
  · exact d1
  · exact d2
  · exact d3
  · exact d4
  · exact d5
  · exact g2
  · exact g3
  · exact g4
  · exact g5
  · exact g6
  · exact g7
  · exact g8
  · exact g9
  · exact g10
  · exact g12

end FanoThreefolds.PanelF.AllLabelsExistence
