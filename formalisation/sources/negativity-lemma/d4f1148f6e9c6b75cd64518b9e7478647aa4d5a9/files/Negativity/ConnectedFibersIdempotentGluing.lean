import Negativity.ConnectedFibersIdempotentDisconnected
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
The characteristic section of a clopen partition is specified by its genuine
local restrictions, rather than by an arbitrary choice of idempotent.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace Negativity

universe u

theorem existsUnique_globalSection_of_disjoint_open_cover
    (X : Scheme.{u}) (U V : X.Opens) (hdisj : U ⊓ V = ⊥)
    (hcover : U ⊔ V = ⊤) :
    ∃! e : Γ(X, ⊤),
      X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op e = 1 ∧
      X.presheaf.map (homOfLE le_top : V ⟶ ⊤).op e = 0 := by
  let W : Bool → X.Opens := fun b => if b then U else V
  let s : ∀ b : Bool, Γ(X, W b) := fun b => match b with
    | true => 1
    | false => 0
  have hcompat : TopCat.Presheaf.IsCompatible X.presheaf W s := by
    intro i j
    cases i <;> cases j
    · rfl
    · have h : W false ⊓ W true = ⊥ := by simpa [W, inf_comm] using hdisj
      haveI : Subsingleton Γ(X, W false ⊓ W true) := by
        simpa only [h] using (inferInstance : Subsingleton Γ(X, ⊥))
      exact Subsingleton.elim _ _
    · have h : W true ⊓ W false = ⊥ := by simpa [W] using hdisj
      haveI : Subsingleton Γ(X, W true ⊓ W false) := by
        simpa only [h] using (inferInstance : Subsingleton Γ(X, ⊥))
      exact Subsingleton.elim _ _
    · rfl
  have hcov : (⊤ : X.Opens) ≤ iSup W := by
    simp [W, iSup_bool_eq, hcover]
  obtain ⟨e, he, huniq⟩ := X.sheaf.existsUnique_gluing' W ⊤
    (fun _ => homOfLE le_top) hcov s hcompat
  refine ⟨e, ?_, ?_⟩
  · constructor
    · exact he true
    · exact he false
  · intro e' he'
    apply huniq e'
    intro b
    cases b
    · exact he'.2
    · exact he'.1

end Negativity
