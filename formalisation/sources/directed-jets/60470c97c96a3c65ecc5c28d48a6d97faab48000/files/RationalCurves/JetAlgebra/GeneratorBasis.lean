import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A spanning family over the actual function field contains a basis
subfamily. Selecting original generators rather than rational linear
combinations preserves their global line-bundle twist. -/

namespace RationalCurves.JetAlgebra
noncomputable section

theorem exists_basis_subfamily {K M ι : Type*} [Field K] [AddCommGroup M]
    [Module K M] [FiniteDimensional K M] (v : ι → M)
    (hv : Submodule.span K (Set.range v) = ⊤) :
    ∃ a : Fin (Module.finrank K M) → ι,
      ∃ b : Module.Basis (Fin (Module.finrank K M)) K M, ∀ j, b j = v (a j) := by
  classical
  let h : ⊤ ≤ Submodule.span K (Set.range v) := hv.symm.le
  let b := Module.Basis.ofSpan h
  let := FiniteDimensional.fintypeBasisIndex b
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  let c := b.reindex e
  have hm : ∀ j, c j ∈ Set.range v := by
    intro j
    exact Module.Basis.ofSpan_subset h ⟨e.symm j, by simp only [c, b, Module.Basis.reindex_apply]⟩
  choose a ha using hm
  exact ⟨a, c, fun j => (ha j).symm⟩

end
end RationalCurves.JetAlgebra
