import FanoThreefolds.ClaudeGenusEightExistenceUnit02
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! The universal family of Plücker sections over the 75-coefficient ring, and the
coefficient identities used for the fibre comparison. -/

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u

namespace FanoThreefolds.PanelE.Claude20261209.GenusEight.Ring
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

def quad (R : Type u) [CommRing R] (a b c d e f : Fin 15) : polyGrading R 14 2 :=
  ⟨X a * X b - X c * X d + X e * X f,
    (((isHomogeneous_X R a).mul (isHomogeneous_X R b)).sub
      ((isHomogeneous_X R c).mul (isHomogeneous_X R d))).add
      ((isHomogeneous_X R e).mul (isHomogeneous_X R f))⟩

def quadrics (R : Type u) [CommRing R] : Fin 15 → polyGrading R 14 2 :=
  ![quad R 0 9 1 6 2 5, quad R 0 10 1 7 3 5, quad R 0 11 1 8 4 5, quad R 0 12 2 7 3 6,
    quad R 0 13 2 8 4 6, quad R 0 14 3 8 4 7, quad R 1 12 2 10 3 9, quad R 1 13 2 11 4 9,
    quad R 1 14 3 11 4 10, quad R 2 14 3 13 4 12, quad R 5 12 6 10 7 9, quad R 5 13 6 11 8 9,
    quad R 5 14 7 11 8 10, quad R 6 14 7 13 8 12, quad R 9 14 10 13 11 12]

def grass (R : Type u) [CommRing R] : (AlgebraicGeometry.Proj (polyGrading R 14)).IdealSheafData :=
  ⨆ i : Fin 15, formIdeal R 2 (quadrics R i)

def cut (R : Type u) [CommRing R] (L : Fin 5 → polyGrading R 14 1) :
    (AlgebraicGeometry.Proj (polyGrading R 14)).IdealSheafData :=
  grass R ⊔ ⨆ i : Fin 5, formIdeal R 1 (L i)

theorem quadrics_field (k : Type u) [Field k] (i : Fin 15) :
    quadrics k i = API20261208.GenusEight.pluckerQuadrics k i := by
  fin_cases i <;> rfl

theorem cut_field (k : Type u) [Field k] (L : Fin 5 → polyGrading k 14 1) :
    cut k L = API20261208.GenusEight.sectionIdeal k L := by
  simp only [cut, grass, API20261208.GenusEight.sectionIdeal, API20261208.GenusEight.grassmannIdeal,
    quadrics_field]
  rfl

theorem map_quadrics {R S : Type u} [CommRing R] [CommRing S] (h : R →+* S) (i : Fin 15) :
    MvPolynomial.map h (quadrics R i).val = (quadrics S i).val := by
  fin_cases i <;> simp [quadrics, quad]

/-- The universal linear forms. -/
def uLin (k : Type u) [CommRing k] (i : Fin 5) : polyGrading (Coeff k) 14 1 :=
  ⟨∑ j : Fin 15, C (X (i, j) : Coeff k) * X j,
    IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ j⟩

def univ (k : Type u) [CommRing k] : (AlgebraicGeometry.Proj (polyGrading (Coeff k) 14)).IdealSheafData :=
  cut (Coeff k) (uLin k)

theorem linear_expand {K : Type u} [Field K] (l : polyGrading K 14 1) :
    ∑ j : Fin 15, C (l.val.coeff (Finsupp.single j 1)) * X j = l.val := by
  classical
  apply MvPolynomial.ext
  intro m
  rw [coeff_sum]
  by_cases single : ∃ j : Fin 15, Finsupp.single j 1 = m
  · obtain ⟨j, rfl⟩ := single
    simp [coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff]
  · have mon (j : Fin 15) : Finsupp.single j 1 ≠ m := fun hj => single ⟨j, hj⟩
    have zero : l.val.coeff m = 0 := by
      by_contra nz
      have total := (show l.val.IsHomogeneous 1 from l.2).degree_eq_sum_deg_support
        (mem_support_iff.mpr nz)
      obtain ⟨j, hj⟩ := (Finsupp.sum_eq_one_iff m).mp total.symm
      exact single ⟨j, hj.symm⟩
    simp [coeff_C_mul, coeff_X, mon, zero]

theorem map_uLin (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (L : Fin 5 → Lin K) (i : Fin 5) :
    MvPolynomial.map (specialize k L) (uLin k i).val = (L i).val := by
  refine Eq.trans ?_ (linear_expand (L i))
  change MvPolynomial.map (specialize k L) (∑ j : Fin 15, C (X (i, j) : Coeff k) * X j) = _
  simp [specialize, map_sum]

end
end FanoThreefolds.PanelE.Claude20261209.GenusEight.Ring
