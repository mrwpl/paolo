import FanoThreefolds.NativeGenusNineConstructionTestSlice
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Free

open Polynomial
universe u
namespace FanoThreefolds.PanelE.GenusNine.TestSlice

noncomputable section

def squareEquation (R : Type u) [CommRing R] : R[X] := X ^ 2 - 1
def quarticEquation (R : Type u) [CommRing R] : R[X] := X ^ 4 + squareEquation R

theorem square_degree (R : Type u) [CommRing R] [Nontrivial R] :
    (squareEquation R).degree = 2 := by
  simpa only [squareEquation, map_one] using
    (degree_X_pow_sub_C (by decide : 0 < 2) (1 : R)).trans (by decide : ((2 : ℕ) : WithBot ℕ) = 2)

theorem quartic_degree (R : Type u) [CommRing R] [Nontrivial R] :
    (quarticEquation R).degree = 4 := by
  unfold quarticEquation
  calc
    _ = (X ^ 4 : R[X]).degree := degree_add_eq_left_of_degree_lt (by
      rw [square_degree, degree_X_pow]
      decide)
    _ = 4 := (degree_X_pow 4).trans (by decide : ((4 : ℕ) : WithBot ℕ) = 4)

theorem square_monic (R : Type u) [CommRing R] : (squareEquation R).Monic :=
  monic_X_pow_sub_one (by decide)

theorem quartic_monic (R : Type u) [CommRing R] [Nontrivial R] : (quarticEquation R).Monic := by
  apply monic_X_pow_add
  rw [square_degree]
  norm_num

abbrev QuarticAlgebra (k : Type u) [CommRing k] := AdjoinRoot (quarticEquation k)
abbrev FirstSign (k : Type u) [CommRing k] := AdjoinRoot (squareEquation (QuarticAlgebra k))
abbrev SliceAlgebra (k : Type u) [CommRing k] := AdjoinRoot (squareEquation (FirstSign k))

/-- The sixteen monomials in one quartic root and two square roots form a
basis for the actual test algebra. This calculation retains multiplicities. -/
theorem slice_rank (k : Type u) [Field k] :
    Module.finrank k (SliceAlgebra k) = 16 := by
  letI : Nontrivial (QuarticAlgebra k) := (AdjoinRoot.nontrivial_iff_of_monic (quartic_monic k)).2
    (by rw [quartic_degree]; norm_num)
  letI : Nontrivial (FirstSign k) := (AdjoinRoot.nontrivial_iff_of_monic (square_monic (QuarticAlgebra k))).2
    (by rw [square_degree]; norm_num)
  let b := (AdjoinRoot.powerBasis' (quartic_monic k)).basis
  let c := (AdjoinRoot.powerBasis' (square_monic (QuarticAlgebra k))).basis
  let d := (AdjoinRoot.powerBasis' (square_monic (FirstSign k))).basis
  calc
    _ = Fintype.card ((Fin (quarticEquation k).natDegree × Fin (squareEquation (QuarticAlgebra k)).natDegree) ×
        Fin (squareEquation (FirstSign k)).natDegree) := Module.finrank_eq_card_basis ((b.smulTower c).smulTower d)
    _ = 16 := by
      simp only [Fintype.card_prod, Fintype.card_fin,
        natDegree_eq_of_degree_eq_some (quartic_degree k),
        natDegree_eq_of_degree_eq_some (square_degree (QuarticAlgebra k)),
        natDegree_eq_of_degree_eq_some (square_degree (FirstSign k))]

variable {k R : Type u} [CommRing k] [CommRing R]

def evaluation (κ : k →+* R) (p : Parameters R) : SliceAlgebra k →+* R :=
  let a : QuarticAlgebra k →+* R := AdjoinRoot.lift κ p.y (by
    simp [quarticEquation, squareEquation, ← add_sub_assoc, p.quartic])
  let b : FirstSign k →+* R := AdjoinRoot.lift a p.e (by simp [squareEquation, p.e_sq])
  AdjoinRoot.lift b p.f (by simp [squareEquation, p.f_sq])

def coefficientHom (k : Type u) [CommRing k] : k →+* SliceAlgebra k :=
  (AdjoinRoot.of (squareEquation (FirstSign k))).comp
    ((AdjoinRoot.of (squareEquation (QuarticAlgebra k))).comp (AdjoinRoot.of (quarticEquation k)))

def yRoot (k : Type u) [CommRing k] : SliceAlgebra k :=
  AdjoinRoot.of _ (AdjoinRoot.of _ (AdjoinRoot.root (quarticEquation k)))

def eRoot (k : Type u) [CommRing k] : SliceAlgebra k :=
  AdjoinRoot.of _ (AdjoinRoot.root (squareEquation (QuarticAlgebra k)))

def fRoot (k : Type u) [CommRing k] : SliceAlgebra k :=
  AdjoinRoot.root (squareEquation (FirstSign k))

theorem evaluation_on_coordinates (κ : k →+* R) (p : Parameters R) :
    (evaluation κ p).comp (coefficientHom k) = κ ∧
    evaluation κ p (yRoot k) = p.y ∧ evaluation κ p (eRoot k) = p.e ∧ evaluation κ p (fRoot k) = p.f := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    simp [evaluation, coefficientHom, AdjoinRoot.lift_of]
  · simp [evaluation, yRoot, AdjoinRoot.lift_of]
  · simp [evaluation, eRoot, AdjoinRoot.lift_of]
  · simp [evaluation, fRoot]

theorem evaluation_unique (κ : k →+* R) (p : Parameters R) (φ : SliceAlgebra k →+* R)
    (hκ : φ.comp (coefficientHom k) = κ) (hy : φ (yRoot k) = p.y)
    (he : φ (eRoot k) = p.e) (hf : φ (fRoot k) = p.f) : φ = evaluation κ p := by
  obtain ⟨c, y, e, f⟩ := evaluation_on_coordinates κ p
  apply AdjoinRoot.ringHom_ext
  · apply AdjoinRoot.ringHom_ext
    · apply AdjoinRoot.ringHom_ext
      · exact hκ.trans c.symm
      · exact hy.trans y.symm
    · exact he.trans e.symm
  · exact hf.trans f.symm

end
end FanoThreefolds.PanelE.GenusNine.TestSlice
