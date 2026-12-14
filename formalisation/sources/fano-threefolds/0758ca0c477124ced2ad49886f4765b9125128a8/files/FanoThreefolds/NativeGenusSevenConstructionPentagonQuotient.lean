import FanoThreefolds.NativeGenusSevenConstructionPentagonAlgebra
import FanoThreefolds.NativeGenusSevenConstructionPentagonRoot
import Mathlib.RingTheory.MvPolynomial.Basic

open MvPolynomial
namespace FanoThreefolds.PanelE.GenusSeven.Pentagon
noncomputable section

variable {k R S : Type*} [Field k] [CommRing R] [CommRing S]

theorem residual_map (φ : R →+* S) (s : R) (t : Fin 5 → R) (i : Fin 5) :
    φ (residual s t i) = residual (φ s) (φ ∘ t) i := by
  fin_cases i <;> simp [residual]

def affineIdeal (k : Type*) [Field k] : Ideal (MvPolynomial (Fin 5) k) :=
  Ideal.span (Set.range (residual 1 (X (R := k) : Fin 5 → _)))

abbrev AffineAlgebra (k : Type*) [Field k] := MvPolynomial (Fin 5) k ⧸ affineIdeal k

abbrev coefficient (k : Type*) [Field k] : k →+* AffineAlgebra k :=
  (Ideal.Quotient.mk _).comp C

def coordinate (k : Type*) [Field k] (i : Fin 5) : AffineAlgebra k :=
  Ideal.Quotient.mk _ (X i)

theorem coordinate_rel (k : Type*) [Field k] (i : Fin 5) :
    residual 1 (coordinate k) i = 0 := by
  have h := residual_map (Ideal.Quotient.mk (affineIdeal k)) 1 (X (R := k)) i
  rw [map_one] at h
  exact h.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩))

def toRoot (k : Type*) [Field k] : AffineAlgebra k →+* RootAlgebra k := by
  let κ := AdjoinRoot.of (equation k)
  let a := AdjoinRoot.root (equation k)
  let v := powers a
  let φ := eval₂Hom κ v
  have kills : affineIdeal k ≤ RingHom.ker φ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply RingHom.mem_ker.mpr
    have h := residual_map φ 1 (X (R := k)) i
    have vars : φ ∘ (X (R := k)) = v := funext (fun j => eval₂Hom_X' κ v j)
    rw [map_one, vars] at h
    exact h.trans (residual_powers a (root_equation k) i)
  exact Ideal.Quotient.lift _ φ (fun _ hx => RingHom.mem_ker.mp (kills hx))

theorem toRoot_coefficient (k : Type*) [Field k] (x : k) :
    toRoot k (coefficient k x) = AdjoinRoot.of (equation k) x := by
  simp [toRoot, coefficient]

theorem toRoot_coordinate (k : Type*) [Field k] (i : Fin 5) :
    toRoot k (coordinate k i) = powers (AdjoinRoot.root (equation k)) i := by
  simp [toRoot, coordinate]

private theorem coordinate_equation (k : Type*) [Field k] :
    (equation k).eval₂ (coefficient k) (coordinate k 0) = 0 := by
  simp [equation, (solve (coordinate k) (coordinate_rel k)).2]

def fromRoot (k : Type*) [Field k] : RootAlgebra k →+* AffineAlgebra k :=
  AdjoinRoot.lift (coefficient k) (coordinate k 0) (coordinate_equation k)

theorem fromRoot_coefficient (k : Type*) [Field k] (x : k) :
    fromRoot k (AdjoinRoot.of (equation k) x) = coefficient k x :=
  AdjoinRoot.lift_of (coordinate_equation k)

theorem fromRoot_root (k : Type*) [Field k] :
    fromRoot k (AdjoinRoot.root (equation k)) = coordinate k 0 :=
  AdjoinRoot.lift_root (coordinate_equation k)

theorem from_to (k : Type*) [Field k] :
    (fromRoot k).comp (toRoot k) = RingHom.id (AffineAlgebra k) := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro x
    exact (congrArg (fromRoot k) (toRoot_coefficient k x)).trans (fromRoot_coefficient k x)
  · intro i
    change fromRoot k (toRoot k (coordinate k i)) = coordinate k i
    rw [toRoot_coordinate]
    have coord := congrFun (solve (coordinate k) (coordinate_rel k)).1 i
    rw [coord]
    fin_cases i <;> simp [powers, fromRoot_root]

theorem to_from (k : Type*) [Field k] :
    (toRoot k).comp (fromRoot k) = RingHom.id (RootAlgebra k) := by
  apply AdjoinRoot.ringHom_ext
  · ext x
    exact (congrArg (toRoot k) (fromRoot_coefficient k x)).trans (toRoot_coefficient k x)
  · exact (congrArg (toRoot k) (fromRoot_root k)).trans (toRoot_coordinate k 0)

/-- The affine slice comparison is an isomorphism of coefficient algebras. -/
def affineEquiv (k : Type*) [Field k] : AffineAlgebra k ≃ₐ[k] RootAlgebra k :=
  AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom (toRoot k) (fromRoot k) (to_from k) (from_to k))
    (toRoot_coefficient k)

theorem affine_rank (k : Type*) [Field k] : Module.finrank k (AffineAlgebra k) = 12 :=
  (affineEquiv k).toLinearEquiv.finrank_eq.trans (root_rank k)

theorem affine_etale (k : Type*) [Field k] [CharZero k] : Algebra.Etale k (AffineAlgebra k) := by
  letI := root_etale k
  exact Algebra.Etale.of_equiv (affineEquiv k).symm

end
end FanoThreefolds.PanelE.GenusSeven.Pentagon
