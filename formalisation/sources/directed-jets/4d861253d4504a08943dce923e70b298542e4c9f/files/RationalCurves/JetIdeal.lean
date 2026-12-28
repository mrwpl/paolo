import RationalCurves.JetEquations
import Mathlib.RingTheory.Ideal.Maps

/-!
# Weighted ideal of a directed fibre

Take the scheme equations, without radicals. The kernel test works over
any coefficient ring, not just at closed or reduced points. A weight piece
is restricted by taking the quotient by the actual intersection with this ideal.
-/

open Polynomial MvPolynomial
open scoped Classical
namespace RationalCurves.Jets
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {I J A K : Type*} [Field K] [Fintype I] {e : ℕ}
  (k : ℕ) (s : I → K) (G : A → MvPolynomial I K) (ω : J → EulerForm K I e)

def generator : (A × Fin (k+1)) ⊕ (J × Fin k) → Coords k I K
  | .inl (a,n) => (equation k s (G a)).coeff n
  | .inr (j,n) => (pfaffEquation k s (ω j)).coeff n

def jetIdeal : Ideal (Coords k I K) := Ideal.span (Set.range (generator k s G ω))

theorem ideal_homogeneous :
    (jetIdeal k s G ω).IsHomogeneous (weightedHomogeneousSubmodule K wt) := by
  apply Ideal.homogeneous_span
  rintro _ ⟨(⟨a,n⟩|⟨j,n⟩),rfl⟩
  · exact ⟨n.val, equation_weight s (G a) n.val⟩
  · exact ⟨n.val+1, pfaff_weight s (ω j) n.val⟩

theorem component_mem {p : Coords k I K} (hp : p ∈ jetIdeal k s G ω) (m : ℕ) :
    weightedHomogeneousComponent wt m p ∈ jetIdeal k s G ω :=
  weightedHomogeneousComponent_mem_of_mem K wt (ideal_homogeneous k s G ω) hp m

theorem ideal_kernel {S : Type*} [CommRing S] (f : Coords k I K →+* S) :
    jetIdeal k s G ω ≤ RingHom.ker f ↔
      (∀ a, Polynomial.X^(k+1) ∣ (equation k s (G a)).map f) ∧
      (∀ j, Polynomial.X^k ∣ (pfaffEquation k s (ω j)).map f) := by
  simp only [jetIdeal, Ideal.span_le, Set.range_subset_iff, SetLike.mem_coe,
    RingHom.mem_ker, X_pow_dvd_iff, Polynomial.coeff_map]
  constructor
  · intro h
    exact ⟨fun a n hn => h (.inl (a,⟨n,hn⟩)), fun j n hn => h (.inr (j,⟨n,hn⟩))⟩
  · rintro ⟨hG,hω⟩ (⟨a,n⟩|⟨j,n⟩)
    · exact hG a n.val n.isLt
    · exact hω j n.val n.isLt

variable {k} {s} (P : Based s k)

omit [Fintype I] in
def specialise : Coords k I K →+* K :=
  MvPolynomial.eval fun x => blockEquiv s k P x.1 x.2

omit [Fintype I] in
theorem specialise_universal (i : I) :
    (universal k s i).map (specialise P) = P.poly i := by
  ext n
  rw [Polynomial.coeff_map]
  cases n with
  | zero => simp [universal_zero, specialise, P.centre]
  | succ n =>
    by_cases hn : n < k
    · rw [universal_block s ⟨n,hn⟩ i, specialise, MvPolynomial.eval_X]
      rfl
    · have hb : (universal k s i).natDegree ≤ k := Based.bound _ _
      rw [coeff_eq_zero_of_natDegree_lt (hb.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt ((P.bound i).trans_lt (by omega)), map_zero]

omit [Fintype I] in
theorem specialise_equation (p : MvPolynomial I K) :
    (equation k s p).map (specialise P) = MvPolynomial.eval₂Hom Polynomial.C P.poly p := by
  have h : (mapRingHom (specialise P)).comp (Polynomial.C.comp MvPolynomial.C) =
      Polynomial.C := by ext; simp [specialise]
  change mapRingHom (specialise P) _ = _
  rw [equation, MvPolynomial.map_eval₂Hom, h]
  simp only [coe_mapRingHom, specialise_universal]

theorem specialise_pfaff (η : EulerForm K I e) :
    (pfaffEquation k s η).map (specialise P) = pfaff η P.poly := by
  simp only [pfaffEquation, pfaff, Polynomial.map_sum, Polynomial.map_mul, specialise_equation,
    ← derivative_map, specialise_universal]

theorem directed_iff :
    Directed k G ω P.poly ↔ jetIdeal k s G ω ≤ RingHom.ker (specialise P) := by
  simp only [ideal_kernel, specialise_equation, specialise_pfaff, Directed, reduce_zero_iff]

variable (k s)

/-- The kernel in weight m, written as a submodule of the homogeneous piece. -/
def weightKernel (m : ℕ) : Submodule K ↥(weightedHomogeneousSubmodule K
    (wt : Fin k × I → ℕ) m) :=
  ((jetIdeal k s G ω).restrictScalars K).comap (weightedHomogeneousSubmodule K wt m).subtype

theorem restriction_surjective (m : ℕ) :
    Function.Surjective (weightKernel k s G ω m).mkQ :=
  Submodule.mkQ_surjective _

end
end RationalCurves.Jets
