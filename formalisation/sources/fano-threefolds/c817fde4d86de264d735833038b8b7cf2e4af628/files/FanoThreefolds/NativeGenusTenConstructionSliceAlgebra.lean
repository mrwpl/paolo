import FanoThreefolds.NativeGenusTenConstructionSlice
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.NormNum

open Polynomial
universe u
namespace FanoThreefolds.PanelE.GenusTen.Adjoint.Slice
noncomputable section

def cubic (R : Type u) [CommRing R] : R[X] := Polynomial.X ^ 3 - 1
def quadratic (R : Type u) [CommRing R] : R[X] := Polynomial.X ^ 2 + (1 - Polynomial.X)

theorem cubic_monic (R : Type u) [CommRing R] : (cubic R).Monic :=
  monic_X_pow_sub_one (by decide)

private theorem tail_lt (R : Type u) [CommRing R] :
    degree (1 - Polynomial.X : R[X]) < ((2 : ℕ) : WithBot ℕ) :=
  (degree_sub_le _ _).trans_lt (max_lt (degree_one_le.trans_lt (by decide))
    (degree_X_le.trans_lt (by decide)))

theorem quadratic_monic (R : Type u) [CommRing R] : (quadratic R).Monic :=
  monic_X_pow_add (tail_lt R)

theorem cubic_degree (R : Type u) [CommRing R] [Nontrivial R] : (cubic R).degree = 3 := by
  simpa only [cubic, map_one] using
    (degree_X_pow_sub_C (by decide : 0 < 3) (1 : R)).trans (by decide : ((3 : ℕ) : WithBot ℕ) = 3)

theorem quadratic_degree (R : Type u) [CommRing R] [Nontrivial R] :
    (quadratic R).degree = 2 := by
  unfold quadratic
  calc
    _ = (Polynomial.X ^ 2 : R[X]).degree := degree_add_eq_left_of_degree_lt (by
      rw [degree_X_pow]
      exact tail_lt R)
    _ = 2 := (degree_X_pow 2).trans (by decide : ((2 : ℕ) : WithBot ℕ) = 2)

abbrev First (k : Type u) [CommRing k] := AdjoinRoot (cubic k)
abbrev Second (k : Type u) [CommRing k] := AdjoinRoot (cubic (First k))
abbrev RootRing (k : Type u) [CommRing k] := AdjoinRoot (quadratic (Second k))

/-- Successive power bases count the length, even in inseparable characteristic. -/
theorem root_rank (k : Type u) [Field k] : Module.finrank k (RootRing k) = 18 := by
  letI : Nontrivial (First k) := (AdjoinRoot.nontrivial_iff_of_monic (cubic_monic k)).2
    (by rw [cubic_degree]; norm_num)
  letI : Nontrivial (Second k) := (AdjoinRoot.nontrivial_iff_of_monic (cubic_monic (First k))).2
    (by rw [cubic_degree]; norm_num)
  let b := (AdjoinRoot.powerBasis' (cubic_monic k)).basis
  let c := (AdjoinRoot.powerBasis' (cubic_monic (First k))).basis
  let d := (AdjoinRoot.powerBasis' (quadratic_monic (Second k))).basis
  calc
    _ = Fintype.card ((Fin (cubic k).natDegree × Fin (cubic (First k)).natDegree) ×
        Fin (quadratic (Second k)).natDegree) := Module.finrank_eq_card_basis ((b.smulTower c).smulTower d)
    _ = 18 := by
      simp only [Fintype.card_prod, Fintype.card_fin,
        natDegree_eq_of_degree_eq_some (cubic_degree k),
        natDegree_eq_of_degree_eq_some (cubic_degree (First k)),
        natDegree_eq_of_degree_eq_some (quadratic_degree (Second k))]

variable {k R : Type u} [CommRing k] [CommRing R]

def coefficient (k : Type u) [CommRing k] : k →+* RootRing k :=
  (AdjoinRoot.of (quadratic (Second k))).comp
    ((AdjoinRoot.of (cubic (First k))).comp (AdjoinRoot.of (cubic k)))

def universal (k : Type u) [CommRing k] : Fin 3 → RootRing k :=
  ![AdjoinRoot.of _ (AdjoinRoot.of _ (AdjoinRoot.root (cubic k))),
    AdjoinRoot.of _ (AdjoinRoot.root (cubic (First k))), AdjoinRoot.root (quadratic (Second k))]

private theorem cubic_root (R : Type u) [CommRing R] : AdjoinRoot.root (cubic R) ^ 3 = 1 := by
  apply sub_eq_zero.mp
  have h : AdjoinRoot.mk (cubic R) (cubic R) = 0 := AdjoinRoot.mk_self
  change AdjoinRoot.mk (cubic R) (Polynomial.X ^ 3 - 1) = 0 at h
  simpa only [map_sub, map_pow, map_one, AdjoinRoot.root] using h

theorem universal_roots (k : Type u) [CommRing k] : roots (universal k) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg ((AdjoinRoot.of (quadratic (Second k))).comp
      (AdjoinRoot.of (cubic (First k)))) (cubic_root k)
    rw [map_pow, map_one] at h
    exact h
  · have h := congrArg (AdjoinRoot.of (quadratic (Second k))) (cubic_root (First k))
    rw [map_pow, map_one] at h
    exact h
  · let p := quadratic (Second k)
    have h : AdjoinRoot.mk p p = 0 := AdjoinRoot.mk_self
    change AdjoinRoot.mk p (Polynomial.X ^ 2 + (1 - Polynomial.X)) = 0 at h
    rw [map_add, map_pow, map_sub, map_one] at h
    change AdjoinRoot.mk p Polynomial.X ^ 2 - AdjoinRoot.mk p Polynomial.X + 1 = 0
    calc
      _ = AdjoinRoot.mk p Polynomial.X ^ 2 + (1 - AdjoinRoot.mk p Polynomial.X) := by ring
      _ = 0 := h

def evaluation (κ : k →+* R) (y : Fin 3 → R) (h : roots y) : RootRing k →+* R :=
  let a : First k →+* R := AdjoinRoot.lift κ (y 0) (by simp [cubic, h.1])
  let b : Second k →+* R := AdjoinRoot.lift a (y 1) (by simp [cubic, h.2.1])
  AdjoinRoot.lift b (y 2) (by
    simp only [quadratic, eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one]
    calc
      _ = y 2 ^ 2 - y 2 + 1 := by ring
      _ = 0 := h.2.2)

theorem evaluation_coefficient (κ : k →+* R) (y : Fin 3 → R) (h : roots y) :
    (evaluation κ y h).comp (coefficient k) = κ := by
  ext a
  simp [evaluation, coefficient, AdjoinRoot.lift_of]

theorem evaluation_universal (κ : k →+* R) (y : Fin 3 → R) (h : roots y) :
    evaluation κ y h ∘ universal k = y := by
  funext b
  fin_cases b <;> simp [evaluation, universal, AdjoinRoot.lift_of]

theorem root_hom_ext {f g : RootRing k →+* R} (hc : f.comp (coefficient k) = g.comp (coefficient k))
    (hy : f ∘ universal k = g ∘ universal k) : f = g := by
  apply AdjoinRoot.ringHom_ext
  · apply AdjoinRoot.ringHom_ext
    · apply AdjoinRoot.ringHom_ext
      · exact hc
      · exact congrFun hy 0
    · exact congrFun hy 1
  · exact congrFun hy 2

end
end FanoThreefolds.PanelE.GenusTen.Adjoint.Slice
