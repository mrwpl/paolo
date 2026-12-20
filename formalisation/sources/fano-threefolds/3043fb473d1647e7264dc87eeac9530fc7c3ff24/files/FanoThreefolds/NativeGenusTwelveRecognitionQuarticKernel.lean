import FanoThreefolds.NativeGenusTwelveRecognitionQuadraticImage
import FanoThreefolds.NativeGenusBoundProjectionCore

/-! A possible quartic equation of the four triple sections generates
the prime ideal of the quadratic image after division by the common line. -/

open Module MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open scoped Pointwise
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
  {ρ : R →ₐ[k] k} {V : Submodule k R} {z : Fin 4 → R}

abbrev FourRing (k : Type u) [Field k] := MvPolynomial (Fin 4) k
attribute [local instance] MvPolynomial.gradedAlgebra

namespace Frame
variable [CharZero k] (f : Frame ρ)

private theorem linear_reading (hz : ∀ i, z i ∈ RingHom.ker ρ ^ 3)
    {G : FourRing k} (h : G ∈ FourForms k 1) :
    aeval z G ∈ RingHom.ker ρ ^ 3 ∧ f.lead 3 (aeval z G) = aeval (f.lead 3 ∘ z) G := by
  change G ∈ homogeneousSubmodule (Fin 4) k 1 at h
  rw [homogeneousSubmodule_one_eq_span_X] at h
  refine Submodule.span_induction (p := fun p _ =>
    aeval z p ∈ RingHom.ker ρ ^ 3 ∧ f.lead 3 (aeval z p) = aeval (f.lead 3 ∘ z) p)
    ?_ ?_ ?_ ?_ h
  · rintro _ ⟨i,rfl⟩
    rw [aeval_X,aeval_X]
    exact ⟨hz i,rfl⟩
  · rw [map_zero,map_zero,map_zero]
    exact ⟨Ideal.zero_mem _,rfl⟩
  · rintro p q _ _ ⟨hp,ep⟩ ⟨hq,eq⟩
    rw [map_add,map_add,map_add,ep,eq]
    exact ⟨Ideal.add_mem _ hp hq,rfl⟩
  · rintro c p _ ⟨hp,ep⟩
    rw [map_smul,map_smul,map_smul,ep]
    exact ⟨by rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hp,rfl⟩

theorem leading_evaluation (hz : ∀ i, z i ∈ RingHom.ker ρ ^ 3)
    (n : ℕ) {G : FourRing k} (h : G ∈ FourForms k (n+1)) :
    aeval z G ∈ RingHom.ker ρ ^ (3*(n+1)) ∧
      f.lead (3*(n+1)) (aeval z G) = aeval (f.lead 3 ∘ z) G := by
  induction n generalizing G with
  | zero => exact f.linear_reading hz h
  | succ n ih =>
    change G ∈ homogeneousSubmodule (Fin 4) k ((n+1)+1) at h
    rw [← homogeneousSubmodule_one_pow,pow_succ,homogeneousSubmodule_one_pow] at h
    rw [Nat.mul_succ 3 (n+1)]
    refine Submodule.mul_induction_on h ?_ ?_
    · intro p hp q hq
      obtain ⟨mp,ep⟩ := ih hp
      obtain ⟨mq,eq⟩ := f.linear_reading hz hq
      rw [map_mul (aeval (R := k) z) p q,
        map_mul (aeval (R := k) (f.lead 3 ∘ z)) p q,f.lead_mul mp mq,ep,eq,pow_add]
      exact ⟨Ideal.mul_mem_mul mp mq,rfl⟩
    · rintro p q ⟨mp,ep⟩ ⟨mq,eq⟩
      rw [map_add,map_add,map_add,ep,eq]
      exact ⟨Ideal.add_mem _ mp mq,rfl⟩

variable [IsDomain R] [IsAlgClosed k] (o : Orders V ρ)
    (gen : Submodule.span k (Set.range z) = orderSpace V ρ 3)

include f o gen in
private theorem minimal_degree {I : Ideal (FourRing k)}
    (hom : I.IsHomogeneous (polyGrading k 3))
    (inc : I ≤ RingHom.ker (aeval (R := k) z))
    (g : FourRing k) (hg : g ∈ I) (small : g.totalDegree ≤ 3) : g = 0 := by
  rw [← sum_homogeneousComponent g]
  apply Finset.sum_eq_zero
  intro d hd
  have dc : d ≤ g.totalDegree := by simpa using Finset.mem_range.mp hd
  let c := homogeneousComponent d g
  have deg : c ∈ FourForms k d := homogeneousComponent_mem d g
  have mem : c ∈ I := homogeneousComponent_mem_of_mem hom hg d
  have zero : aeval z c = 0 := inc mem
  change c = 0
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 by omega) with e|e|e|e
  · rw [e] at deg
    have eq := totalDegree_eq_zero_iff_eq_C.mp
      (Nat.eq_zero_of_le_zero (IsHomogeneous.totalDegree_le deg))
    have van : c.coeff 0 = 0 := by
      rw [eq,aeval_C] at zero
      exact (map_eq_zero_iff _ (algebraMap k R).injective).mp zero
    exact eq.trans (by rw [van,map_zero])
  · rw [e] at deg
    exact f.triple_linear o gen ⟨c,deg⟩ zero
  · rw [e] at deg
    exact f.triple_square o gen ⟨c,deg⟩ zero
  · rw [e] at deg
    exact f.triple_cubic o gen ⟨c,deg⟩ zero

include f o gen in
theorem prime_quartic {G : FourRing k} (deg : G ∈ FourForms k 4) (nz : G ≠ 0)
    (eq : aeval z G = 0) : Prime G := by
  let I := RingHom.ker (aeval (R := k) z)
  letI iP : I.IsPrime := RingHom.ker_isPrime _
  let P := I.homogeneousCore (polyGrading k 3)
  letI pP : P.toIdeal.IsPrime := iP.homogeneousCore
  have inc : P.toIdeal ≤ I := Ideal.toIdeal_homogeneousCore_le _ _
  have mem : G ∈ P.toIdeal :=
    Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨4,deg⟩ (show G ∈ I from eq)
  have size := IsHomogeneous.totalDegree deg nz
  apply Irreducible.prime
  refine ⟨fun u => ?_,?_⟩
  · have s := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp u).2
    omega
  intro p q split
  have nn : p*q ≠ 0 := split ▸ nz
  have np := left_ne_zero_of_mul nn
  have nq := right_ne_zero_of_mul nn
  have sum : p.totalDegree + q.totalDegree = 4 := by
    rw [← totalDegree_mul_of_isDomain np nq,← split,size]
  have unit (a : FourRing k) (na : a ≠ 0) (e : a.totalDegree = 0) : IsUnit a := by
    have h := totalDegree_eq_zero_iff_eq_C.mp e
    have nc : a.coeff 0 ≠ 0 := fun z => na (h.trans (by rw [z,map_zero]))
    exact MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mpr ⟨isUnit_iff_ne_zero.mpr nc,e⟩
  rw [split] at mem
  rcases pP.mem_or_mem mem with hp|hq
  · have big : ¬p.totalDegree ≤ 3 := fun e => np
      (f.minimal_degree o gen P.isHomogeneous inc p hp e)
    exact Or.inr (unit q nq (by omega))
  · have big : ¬q.totalDegree ≤ 3 := fun e => nq
      (f.minimal_degree o gen P.isHomogeneous inc q hq e)
    exact Or.inl (unit p np (by omega))

variable (d : Factor (f.leading V 3)) {w : Fin 4 → PlaneRing k}
    (span : Submodule.span k (Set.range w) = d.B)
    (hz : ∀ i, z i ∈ orderSpace V ρ 3) (lead : ∀ i, f.lead 3 (z i) = d.h*w i)

include hz lead in
theorem quartic_jet {G : FourRing k} (deg : G ∈ FourForms k 4) (eq : aeval z G = 0) :
    aeval w G = 0 := by
  have read := (f.leading_evaluation (z := z) (fun i => (hz i).2) 3 deg).2
  have ev : f.lead 3 ∘ z = fun i => w i * d.h :=
    funext fun i => (lead i).trans (mul_comm _ _)
  rw [eq,map_zero,ev,Quadrics.eval_scale w d.h 3 deg] at read
  exact (mul_eq_zero.mp read.symm).resolve_right (pow_ne_zero _ d.ne)

include o gen span hz lead in
theorem quartic_kernel {G : FourRing k} (deg : G ∈ FourForms k 4)
    (nz : G ≠ 0) (eq : aeval z G = 0) :
    RingHom.ker (aeval (R := k) w) = Ideal.span {G} := by
  let P := RingHom.ker (aeval (R := k) w)
  letI : P.IsPrime := RingHom.ker_isPrime _
  have mem : G ∈ P := f.quartic_jet d hz lead deg eq
  have low : 1 ≤ P.height := by
    have strict : ⊥ < P := bot_lt_iff_ne_bot.mpr (fun e => nz (show G ∈ (⊥ : Ideal (FourRing k)) from e ▸ mem))
    exact (by simpa using add_le_add_right (zero_le (⊥ : Ideal (FourRing k)).height) 1 :
      (1 : ℕ∞) ≤ (⊥ : Ideal (FourRing k)).height + 1).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime strict)
  have high : P.height ≤ 1 := Quadrics.height_bound d.quad d.rank span
  exact Ideal.eq_span_singleton_of_height_eq_one (le_antisymm high low) mem
    (f.prime_quartic o gen deg nz eq)

include o gen span hz lead in
theorem quartic_comparison {F G : FourRing k} (hF : F ∈ FourForms k 4)
    (hG : G ∈ FourForms k 4) (nf : F ≠ 0) (zf : aeval z F = 0)
    (zg : aeval z G = 0) : ∃ c : k, G = c • F := by
  by_cases ng : G = 0
  · exact ⟨0,ng.trans (zero_smul _ _).symm⟩
  have mem : G ∈ RingHom.ker (aeval (R := k) w) := f.quartic_jet d hz lead hG zg
  rw [f.quartic_kernel o gen d span hz lead hF nf zf,Ideal.mem_span_singleton] at mem
  obtain ⟨t,ht⟩ := mem
  have nt : t ≠ 0 := right_ne_zero_of_mul (ht ▸ ng : F*t ≠ 0)
  have bound := IsHomogeneous.totalDegree hG ng
  rw [ht,totalDegree_mul_of_isDomain nf nt,IsHomogeneous.totalDegree hF nf] at bound
  have e := totalDegree_eq_zero_iff_eq_C.mp (show t.totalDegree = 0 by omega)
  exact ⟨t.coeff 0,ht.trans (by rw [smul_eq_C_mul,← e,mul_comm])⟩

end Frame
end FanoThreefolds.PanelE.GenusTwelveRecognition
