import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Fintype.Fin

open MvPolynomial

universe u

namespace FanoThreefolds.PanelE.GenusSix.Direction

variable {k : Type u} [Field k] {n : ℕ}

private theorem linear_expand (F : homogeneousSubmodule (Fin n) k 1) :
    ∑ i : Fin n, C (F.val.coeff (Finsupp.single i 1)) * X i = F.val := by
  classical
  apply MvPolynomial.ext
  intro v
  rw [coeff_sum]
  by_cases hv : ∃ i : Fin n, Finsupp.single i 1 = v
  · obtain ⟨i, rfl⟩ := hv
    simp [coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff]
  · have off (i : Fin n) : Finsupp.single i 1 ≠ v := fun e => hv ⟨i, e⟩
    have zero : F.val.coeff v = 0 := by
      by_contra hn
      have deg := (show F.val.IsHomogeneous 1 from F.2).degree_eq_sum_deg_support
        (mem_support_iff.mpr hn)
      obtain ⟨i, hi⟩ := (Finsupp.sum_eq_one_iff v).mp deg.symm
      exact hv ⟨i, hi.symm⟩
    simp [coeff_C_mul, coeff_X, off, zero]

/-- The coefficient of the first variable of a linear form. -/
noncomputable def vertexCoefficient (F : homogeneousSubmodule (Fin (n+1)) k 1) : k :=
  F.val.coeff (Finsupp.single 0 1)

/-- Retain the coefficients of the other n variables as a homogeneous linear form. -/
noncomputable def directions (F : homogeneousSubmodule (Fin (n+1)) k 1) :
    homogeneousSubmodule (Fin n) k 1 :=
  ⟨∑ i : Fin n, C (F.val.coeff (Finsupp.single i.succ 1)) * X i,
    IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X k i).C_mul _⟩

theorem decompose_linear (F : homogeneousSubmodule (Fin (n+1)) k 1) :
    F.val = C (vertexCoefficient F) * X 0 + rename Fin.succ (directions F).val := by
  classical
  calc
    _ = ∑ i : Fin (n+1), C (F.val.coeff (Finsupp.single i 1)) * X i := (linear_expand F).symm
    _ = _ := by
      rw [Fin.sum_univ_succ]
      simp only [vertexCoefficient, directions, map_sum, map_mul, rename_C, rename_X]

noncomputable def insertDirection :
    homogeneousSubmodule (Fin n) k 1 →ₗ[k] homogeneousSubmodule (Fin (n+1)) k 1 where
  toFun F := ⟨rename Fin.succ F.val, (show F.val.IsHomogeneous 1 from F.2).rename_isHomogeneous⟩
  map_add' P Q := Subtype.ext ((rename (R := k) Fin.succ).map_add P.val Q.val)
  map_smul' r P := Subtype.ext ((rename (R := k) Fin.succ).toLinearMap.map_smul r P.val)

theorem rename_directions_of_zero (F : homogeneousSubmodule (Fin (n+1)) k 1)
    (h : vertexCoefficient F = 0) : rename Fin.succ (directions F).val = F.val := by
  simpa only [h, map_zero, zero_mul, zero_add] using (decompose_linear F).symm

theorem directions_independent {ι : Type*} (L : ι → homogeneousSubmodule (Fin (n+1)) k 1)
    (independent : LinearIndependent k L) (zero : ∀ i, vertexCoefficient (L i) = 0) :
    LinearIndependent k (fun i => directions (L i)) := by
  apply LinearIndependent.of_comp (insertDirection (k := k) (n := n))
  have rows : insertDirection (k := k) (n := n) ∘ (fun i => directions (L i)) = L :=
    funext fun i => Subtype.ext (rename_directions_of_zero (L i) (zero i))
  rw [rows]
  exact independent

end FanoThreefolds.PanelE.GenusSix.Direction
