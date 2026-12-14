import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.DivisionRing

universe u v w

namespace FanoThreefolds.PanelE.GenusSix.Coordinates

/-- Take the quotient of linear forms by the supplied independent rows, with
the target expressed in a prescribed basis of the right dimension. -/
theorem exists_quotient_with_row_kernel {k : Type u} [Field k] {U : Type v} {V : Type w}
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    {m n r : ℕ} (input : Module.Basis (Fin m) k U) (output : Module.Basis (Fin n) k V)
    (L : Fin r → U) (independent : LinearIndependent k L) (size : n + r = m) :
    ∃ f : U →ₗ[k] V, Function.Surjective f ∧ LinearMap.ker f = Submodule.span k (Set.range L) := by
  classical
  let W := Submodule.span k (Set.range L)
  let : Module.Finite k U := Module.Finite.of_basis input
  let : Module.Finite k V := Module.Finite.of_basis output
  have ambient : Module.finrank k U = m :=
    (Module.finrank_eq_card_basis input).trans (Fintype.card_fin m)
  have target : Module.finrank k V = n :=
    (Module.finrank_eq_card_basis output).trans (Fintype.card_fin n)
  have rows : Module.finrank k W = r :=
    (finrank_span_eq_card independent).trans (Fintype.card_fin r)
  have quotient : Module.finrank k (U ⧸ W) = Module.finrank k V := by
    have sum := W.finrank_quotient_add_finrank
    omega
  let e : (U ⧸ W) ≃ₗ[k] V := LinearEquiv.ofFinrankEq _ _ quotient
  refine ⟨e.toLinearMap.comp W.mkQ, e.surjective.comp W.mkQ_surjective, ?_⟩
  have faithful : LinearMap.ker e.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr e.injective
  rw [LinearMap.ker_comp_of_ker_eq_bot _ faithful, Submodule.ker_mkQ]

end FanoThreefolds.PanelE.GenusSix.Coordinates
