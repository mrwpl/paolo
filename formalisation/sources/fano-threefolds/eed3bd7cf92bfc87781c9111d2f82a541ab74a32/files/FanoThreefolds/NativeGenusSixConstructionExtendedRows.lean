import FanoThreefolds.NativeGenusSixConstructionDirectionForms
import FanoThreefolds.PanelBLinearSubstitution

open MvPolynomial
open FanoThreefolds.PanelB.LinearSection

universe u

namespace FanoThreefolds.PanelE.GenusSix.Coordinates

variable {k : Type u} [Field k] {m n : ℕ}

/-- Extend the substitution on directions by sending the vertex coordinate
to the vertex coordinate. -/
noncomputable def extendRows (b : Fin (m+1) → One k n) :
    Fin ((m+1)+1) → One k (n+1) :=
  Fin.cases (variableForm k (n+1) 0) (fun i => Direction.insertDirection (b i))

theorem extendRows_directions (b : Fin (m+1) → One k n) (p : MvPolynomial (Fin (m+1)) k) :
    substitution (extendRows b) (rename Fin.succ p) = rename Fin.succ (substitution b p) := by
  have maps : (substitution (extendRows b)).toRingHom.comp (rename (R := k) Fin.succ).toRingHom =
      (rename (R := k) Fin.succ).toRingHom.comp (substitution b).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change substitution (extendRows b) (rename Fin.succ (C r)) =
        rename Fin.succ (substitution b (C r))
      rw [rename_C, substitution_C, substitution_C, rename_C]
    · intro i
      change substitution (extendRows b) (rename Fin.succ (X i)) =
        rename Fin.succ (substitution b (X i))
      rw [rename_X, substitution_X, substitution_X] <;> rfl
  exact RingHom.congr_fun maps p

theorem extendRows_vertex (b : Fin (m+1) → One k n) :
    substitution (extendRows b) (X 0) = X 0 := by
  rw [substitution_X] <;> rfl

theorem extendRows_span (b : Fin (m+1) → One k n) (hb : Submodule.span k (Set.range b) = ⊤) :
    Submodule.span k (Set.range (extendRows b)) = ⊤ := by
  let S := Submodule.span k (Set.range (extendRows b))
  let ins : One k n →ₗ[k] One k (n+1) := Direction.insertDirection
  have maps : (Submodule.span k (Set.range b)).map ins ≤ S := by
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    change extendRows b i.succ ∈ Submodule.span k (Set.range (extendRows b))
    exact Submodule.subset_span (Set.mem_range_self i.succ)
  have old (i : Fin (n+1)) : ins (variableForm k n i) ∈ S := by
    have inSpan : variableForm k n i ∈ Submodule.span k (Set.range b) := by rw [hb]; trivial
    exact maps ⟨variableForm k n i, inSpan, rfl⟩
  apply top_unique
  rw [← (variableBasis k (n+1)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  rw [variableBasis_apply]
  refine Fin.cases ?_ (fun i => ?_) j
  · change extendRows b 0 ∈ Submodule.span k (Set.range (extendRows b))
    exact Submodule.subset_span (Set.mem_range_self (0 : Fin ((m+1)+1)))
  · have eqVar : ins (variableForm k n i) = variableForm k (n+1) i.succ :=
      Subtype.ext (rename_X Fin.succ i)
    exact eqVar ▸ old i

end FanoThreefolds.PanelE.GenusSix.Coordinates
