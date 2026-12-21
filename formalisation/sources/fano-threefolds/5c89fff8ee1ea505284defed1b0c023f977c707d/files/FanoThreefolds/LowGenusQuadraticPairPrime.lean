import FanoThreefolds.LowGenusGradedFactors
import FanoThreefolds.LowGenusQuadraticSequence
import StacksFrontier.AlgebraicGeometry.GradedQuotient
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

open MvPolynomial

universe u v
namespace FanoThreefolds.PanelE.QuadricNet

attribute [local instance] MvPolynomial.gradedAlgebra

/-- On a factorial quadratic hypersurface a second independent quadric vanishing
on a nondegenerate integral image cuts a prime divisor in the whole homogeneous
coordinate ring. In particular this includes singular first quadrics. -/
theorem pairPrime_of_factorial {k : Type u} [Field k] {ι : Type v}
    (F T : homogeneousSubmodule ι k 2)
    [IsDomain (MvPolynomial ι k ⧸ Ideal.span {F.val})]
    [UniqueFactorizationMonoid (MvPolynomial ι k ⧸ Ideal.span {F.val})]
    (p : Ideal (MvPolynomial ι k)) [p.IsPrime] (inF : F.val ∈ p) (inT : T.val ∈ p)
    (low : ∀ a ∈ p, a.totalDegree ≤ 1 → a = 0) (outside : T.val ∉ Ideal.span {F.val}) :
    (Ideal.span {F.val,T.val}).IsPrime := by
  classical
  let I : Ideal (MvPolynomial ι k) := Ideal.span {F.val}
  let A := MvPolynomial ι k ⧸ I
  let π := Ideal.Quotient.mk I
  let G := Stacks.GradedQuotient.grading (homogeneousSubmodule ι k) I
  have homogeneous : I.IsHomogeneous (homogeneousSubmodule ι k) := by
    apply Ideal.homogeneous_span
    intro x hx
    have e : x = F.val := Set.mem_singleton_iff.mp hx
    subst x
    exact ⟨2,F.property⟩
  letI : GradedRing G := Stacks.GradedQuotient.gradedRing (homogeneousSubmodule ι k) I homogeneous
  have inc : I ≤ p := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr inF)
  have down : (p.map π).comap π = p := Ideal.comap_map_mk inc
  have prime : (p.map π).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime inc
  have zeroUnits (a : A) (h : a ∈ G 0) (nz : a ≠ 0) : IsUnit a := by
    obtain ⟨b,hb,rfl⟩ := (Stacks.GradedQuotient.mem_grading _ _).1 h
    have deg : b.totalDegree = 0 :=
      Nat.eq_zero_of_le_zero (MvPolynomial.IsHomogeneous.totalDegree_le hb)
    have eq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp deg
    have bn : b.coeff 0 ≠ 0 := by
      intro e
      apply nz
      conv_lhs => rw [eq,e,map_zero,map_zero]
    change IsUnit (π b)
    have unit : IsUnit (MvPolynomial.C (b.coeff 0) : MvPolynomial ι k) :=
      (isUnit_iff_ne_zero.mpr bn).map MvPolynomial.C
    exact (congrArg (fun z : MvPolynomial ι k => IsUnit (π z)) eq).mpr (unit.map π)
  have noLinear (a : A) (ha : a ∈ G 0) (b : A) (hb : b ∈ G 1) (mem : a+b ∈ p.map π) :
      a+b = 0 := by
    obtain ⟨c,hc,rfl⟩ := (Stacks.GradedQuotient.mem_grading _ _).1 ha
    obtain ⟨d,hd,rfl⟩ := (Stacks.GradedQuotient.mem_grading _ _).1 hb
    have m : c+d ∈ (p.map π).comap π := by
      change π (c+d) ∈ p.map π
      simpa only [map_add] using mem
    rw [down] at m
    have deg := (MvPolynomial.totalDegree_add c d).trans (max_le
      (le_trans (MvPolynomial.IsHomogeneous.totalDegree_le hc) (by decide : 0 ≤ 1))
      (MvPolynomial.IsHomogeneous.totalDegree_le hd))
    exact (map_add π c d).symm.trans ((congrArg π (low (c+d) m deg)).trans (map_zero π))
  have nz : π T.val ≠ 0 := fun e => outside (Ideal.Quotient.eq_zero_iff_mem.mp e)
  have member : π T.val ∈ G 2 := (Stacks.GradedQuotient.mem_grading _ _).2 ⟨T.val,T.property,rfl⟩
  have irr := irreducible_quadratic_in_graded_prime G (p.map π) prime zeroUnits noLinear
    (q := π T.val) member
    nz (Ideal.mem_map_of_mem π inT)
  have qprime : (Ideal.span {π T.val}).IsPrime :=
    (Ideal.span_singleton_prime nz).mpr irr.prime
  let J : Ideal (MvPolynomial ι k) := Ideal.span {F.val,T.val}
  have IinJ : I ≤ J := Ideal.span_le.mpr
    (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_insert _ _)))
  have eq : J.map π = Ideal.span {π T.val} := by
    change (Ideal.span {F.val, T.val}).map π = _
    have fz : π F.val = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, fz, Ideal.span_insert_zero]
  have top : ((Ideal.span {π T.val}).comap π) = J := eq ▸ Ideal.comap_map_mk IinJ
  change J.IsPrime
  rw [← top]
  exact qprime.comap π

end FanoThreefolds.PanelE.QuadricNet
