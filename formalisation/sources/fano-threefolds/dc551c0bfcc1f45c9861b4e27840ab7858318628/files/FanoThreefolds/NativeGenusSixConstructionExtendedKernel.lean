import FanoThreefolds.NativeGenusSixConstructionExtendedRows
import FanoThreefolds.NativeGenusSixConstructionQuotientCoordinates

open MvPolynomial
open FanoThreefolds.PanelB.LinearSection
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u

namespace FanoThreefolds.PanelE.GenusSix.Coordinates

variable {k : Type u} [Field k]

/-- Extending a quotient of the ten direction coordinates by the identity in
the vertex coordinate has exactly the three original polynomial relations. -/
theorem extended_polynomial_kernel (M : Fin 3 → One k 9) (L : Fin 3 → One k 10)
    (independent : LinearIndependent k L)
    (agrees : ∀ i, rename Fin.succ (M i).val = (L i).val)
    (b : Fin 10 → One k 6) (spanning : Submodule.span k (Set.range b) = ⊤)
    (kernel : RingHom.ker (substitution b).toRingHom = Ideal.span (Set.range fun i => (M i).val)) :
    RingHom.ker (substitution (extendRows b)).toRingHom =
      Ideal.span (Set.range fun i => (L i).val) := by
  letI : Module.Finite k (One k 10) := Module.Finite.of_basis (variableBasis k 10)
  letI : Module.Finite k (One k 7) := Module.Finite.of_basis (variableBasis k 7)
  let f : One k 10 →ₗ[k] One k 7 := linearPart (extendRows b)
  have onto : Function.Surjective f := linearPart_surjective _ (extendRows_span b spanning)
  have killed (i : Fin 3) : substitution b (M i).val = 0 := by
    have member : (M i).val ∈ RingHom.ker (substitution b).toRingHom := by
      rw [kernel]
      exact Ideal.subset_span (Set.mem_range_self i)
    exact RingHom.mem_ker.mp member
  have inside : Submodule.span k (Set.range L) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change substitution (extendRows b) (L i).val = 0
    rw [← agrees i, extendRows_directions, killed, map_zero]
  have sourceRank : Module.finrank k (One k 10) = 11 :=
    (Module.finrank_eq_card_basis (variableBasis k 10)).trans (Fintype.card_fin _)
  have targetRank : Module.finrank k (One k 7) = 8 :=
    (Module.finrank_eq_card_basis (variableBasis k 7)).trans (Fintype.card_fin _)
  have kernRank : Module.finrank k (LinearMap.ker f) = 3 := by
    have total := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto, finrank_top, targetRank, sourceRank] at total
    omega
  have same : Submodule.span k (Set.range L) = LinearMap.ker f :=
    Submodule.eq_of_le_of_finrank_le inside (by rw [kernRank, finrank_span_eq_card independent, Fintype.card_fin])
  exact polynomial_kernel (extendRows b) onto L same

/-- The same b presents the induced six-plane in P⁹ and the marked seven-plane
in P¹⁰, with no incidental relations in either polynomial coordinate ring. -/
theorem exists_marked_plane_substitution (M : Fin 3 → One k 9) (L : Fin 3 → One k 10)
    (indM : LinearIndependent k M) (indL : LinearIndependent k L)
    (agrees : ∀ i, rename Fin.succ (M i).val = (L i).val) :
    ∃ b : Fin 10 → One k 6, Submodule.span k (Set.range b) = ⊤ ∧
      RingHom.ker (substitution b).toRingHom = Ideal.span (Set.range fun i => (M i).val) ∧
      RingHom.ker (substitution (extendRows b)).toRingHom = Ideal.span (Set.range fun i => (L i).val) := by
  obtain ⟨b, spanning, _, ker⟩ := exists_row_substitution (n := 6) M indM (by decide)
  exact ⟨b, spanning, ker, extended_polynomial_kernel M L indL agrees b spanning ker⟩

end FanoThreefolds.PanelE.GenusSix.Coordinates
