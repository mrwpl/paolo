import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Ideal.BigOperators

open MvPolynomial
universe u v w z
namespace FanoThreefolds.PanelE.GenusSeven.Existence
noncomputable section
namespace PolynomialExtension

variable {k : Type u} [Field k] {α : Type v} {β : Type w} {ι : Type z}

private theorem swap_map (p : MvPolynomial α k) :
    commAlgEquiv k α ι (MvPolynomial.map (C : k →+* MvPolynomial ι k) p) = C p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X p j hp => simp only [map_mul, MvPolynomial.map_X, commAlgEquiv_X, hp]

/-- Extend a polynomial-coordinate map through an arbitrary independent family of parameters. -/
def extend (ι : Type z) (h : MvPolynomial α k →ₐ[k] MvPolynomial β k) :
    MvPolynomial α (MvPolynomial ι k) →+* MvPolynomial β (MvPolynomial ι k) :=
  (commAlgEquiv k β ι).symm.toRingEquiv.toRingHom.comp
    ((MvPolynomial.map h.toRingHom).comp (commAlgEquiv k α ι).toRingEquiv.toRingHom)

theorem extend_surjective (h : MvPolynomial α k →ₐ[k] MvPolynomial β k)
    (hs : Function.Surjective h) : Function.Surjective (extend ι h) :=
  (commAlgEquiv k β ι).symm.surjective.comp
    ((MvPolynomial.map_surjective h.toRingHom hs).comp (commAlgEquiv k α ι).surjective)

theorem swap_extend (h : MvPolynomial α k →ₐ[k] MvPolynomial β k)
    (p : MvPolynomial α (MvPolynomial ι k)) :
    commAlgEquiv k β ι (extend ι h p) =
      MvPolynomial.map h.toRingHom (commAlgEquiv k α ι p) :=
  (commAlgEquiv k β ι).apply_symm_apply _

theorem extend_map (h : MvPolynomial α k →ₐ[k] MvPolynomial β k) (p : MvPolynomial α k) :
    extend ι h (MvPolynomial.map C p) = MvPolynomial.map C (h p) := by
  apply (commAlgEquiv k β ι).injective
  simp only [swap_extend, swap_map, map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

theorem extend_C (h : MvPolynomial α k →ₐ[k] MvPolynomial β k) (c : MvPolynomial ι k) :
    extend ι h (C c) = C c := by
  apply (commAlgEquiv k β ι).injective
  rw [swap_extend, commAlgEquiv_C, commAlgEquiv_C, MvPolynomial.map_map]
  have hc : h.toRingHom.comp (C : k →+* MvPolynomial α k) = C :=
    RingHom.ext (fun a => h.commutes a)
  rw [hc]

theorem map_extend_specialize (h : MvPolynomial α k →ₐ[k] MvPolynomial β k)
    (ε : MvPolynomial ι k →+* k) (hc : ε.comp C = RingHom.id k) (p : MvPolynomial α (MvPolynomial ι k)) :
    MvPolynomial.map ε (extend ι h p) = h (MvPolynomial.map ε p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [extend_C, map_C, map_C]; exact (h.commutes _).symm
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X p j hp =>
    have x : extend ι h (X j) = MvPolynomial.map C (h (X j)) := by
      simpa only [MvPolynomial.map_X] using extend_map h (X j)
    simp only [map_mul, hp, x, MvPolynomial.map_map, hc, MvPolynomial.map_id, MvPolynomial.map_X]

private theorem ker_map_polynomial {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) :
    RingHom.ker (MvPolynomial.map (σ := ι) φ) =
      (RingHom.ker φ).map (MvPolynomial.C : A →+* MvPolynomial ι A) := by
  classical
  apply le_antisymm
  · intro p hp
    have coeff (v : ι →₀ ℕ) : p.coeff v ∈ RingHom.ker φ := by
      have eqn := congrArg (fun f : MvPolynomial ι B => f.coeff v) (RingHom.mem_ker.mp hp)
      apply RingHom.mem_ker.mpr
      simpa only [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using eqn
    rw [← p.support_sum_monomial_coeff]
    apply Ideal.sum_mem
    intro v hv
    have hC := Ideal.mem_map_of_mem (MvPolynomial.C : A →+* MvPolynomial ι A) (coeff v)
    simpa only [C_mul_monomial, mul_one] using
      ((RingHom.ker φ).map (MvPolynomial.C : A →+* MvPolynomial ι A)).mul_mem_right
        (MvPolynomial.monomial v (1 : A)) hC
  · apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change MvPolynomial.map φ (C a) = 0
    rw [map_C, RingHom.mem_ker.mp ha, map_zero]

theorem ker_extend (h : MvPolynomial α k →ₐ[k] MvPolynomial β k) :
    RingHom.ker (extend ι h) = (RingHom.ker h.toRingHom).map
      (MvPolynomial.map (C : k →+* MvPolynomial ι k)) := by
  let swap := (commAlgEquiv k α ι).toRingEquiv.toRingHom
  have same : RingHom.ker (extend ι h) = (RingHom.ker (MvPolynomial.map (σ := ι) h.toRingHom)).comap swap := by
    ext p
    change extend ι h p = 0 ↔ MvPolynomial.map h.toRingHom (commAlgEquiv k α ι p) = 0
    constructor
    · intro e
      exact (swap_extend h p).symm.trans ((congrArg (commAlgEquiv k β ι) e).trans
        (map_zero (commAlgEquiv k β ι)))
    · intro e
      apply (commAlgEquiv k β ι).injective
      exact ((swap_extend h p).trans e).trans (map_zero (commAlgEquiv k β ι)).symm
  have composite : swap.comp (MvPolynomial.map (C : k →+* MvPolynomial ι k)) = C :=
    RingHom.ext (swap_map (k := k) (α := α) (ι := ι))
  let I := (RingHom.ker h.toRingHom).map (MvPolynomial.map (C : k →+* MvPolynomial ι k))
  have right : I.map swap = (RingHom.ker h.toRingHom).map C := by
    change ((RingHom.ker h.toRingHom).map (MvPolynomial.map (C : k →+* MvPolynomial ι k))).map swap = _
    rw [Ideal.map_map, composite]
  rw [same, ker_map_polynomial, ← right]
  exact Ideal.comap_map_of_bijective swap (commAlgEquiv k α ι).bijective

end PolynomialExtension
end
end FanoThreefolds.PanelE.GenusSeven.Existence
