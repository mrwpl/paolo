import FanoThreefolds.NativeGenusSixConstructionRowQuotient
import FanoThreefolds.PanelBLinearSubstitution

open MvPolynomial
open FanoThreefolds.PanelB.LinearSection

universe u

namespace FanoThreefolds.PanelE.GenusSix.Coordinates

/-- Realize independent linear equations by an actual homogeneous polynomial
substitution, with both its linear and its full polynomial kernel. -/
theorem exists_row_substitution {k : Type u} [Field k] {m n r : ℕ}
    (L : Fin r → One k m) (independent : LinearIndependent k L) (size : (n+1) + r = m+1) :
    ∃ b : Fin (m+1) → One k n, Submodule.span k (Set.range b) = ⊤ ∧
      LinearMap.ker (linearPart b) = Submodule.span k (Set.range L) ∧
      RingHom.ker (substitution b).toRingHom = Ideal.span (Set.range fun i => (L i).val) := by
  obtain ⟨f, onto, kernel⟩ := exists_quotient_with_row_kernel
    (variableBasis k m) (variableBasis k n) L independent size
  let b : Fin (m+1) → One k n := fun i => f (variableForm k m i)
  have basisImage : b = f ∘ (variableBasis k m) :=
    funext fun i => (congrArg f (variableBasis_apply k m i)).symm
  have spanning : Submodule.span k (Set.range b) = ⊤ := by
    rw [basisImage, Set.range_comp, Submodule.span_image, (variableBasis k m).span_eq,
      Submodule.map_top, LinearMap.range_eq_top.mpr onto]
  have part : linearPart b = f := by
    apply (variableBasis k m).ext
    intro i
    rw [variableBasis_apply]
    exact linearPart_variable b i
  have kerB : LinearMap.ker (linearPart b) = Submodule.span k (Set.range L) := by
    rw [part]
    exact kernel
  exact ⟨b, spanning, kerB, polynomial_kernel b (linearPart_surjective b spanning) L kerB.symm⟩

end FanoThreefolds.PanelE.GenusSix.Coordinates
