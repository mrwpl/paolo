import FanoThreefolds.NativeGenusNineExistenceCoefficients
import Mathlib.Algebra.MvPolynomial.Equiv

open MvPolynomial
universe u
namespace FanoThreefolds.PanelE.GenusNine.Existence
noncomputable section
namespace PolynomialExtension

variable {k : Type u} [Field k] {α β : Type*}

private theorem swap_map (p : MvPolynomial α k) :
    commAlgEquiv k α Index (MvPolynomial.map (C : k →+* Coeff k) p) = C p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X p j hp => simp only [map_mul, MvPolynomial.map_X, commAlgEquiv_X, hp]

def extend (h : MvPolynomial α k →ₐ[k] MvPolynomial β k) :
    MvPolynomial α (Coeff k) →+* MvPolynomial β (Coeff k) :=
  (commAlgEquiv k β Index).symm.toRingEquiv.toRingHom.comp
    ((MvPolynomial.map h.toRingHom).comp (commAlgEquiv k α Index).toRingEquiv.toRingHom)

theorem extend_surjective (h : MvPolynomial α k →ₐ[k] MvPolynomial β k)
    (hs : Function.Surjective h) : Function.Surjective (extend h) :=
  (commAlgEquiv k β Index).symm.surjective.comp
    ((MvPolynomial.map_surjective h.toRingHom hs).comp (commAlgEquiv k α Index).surjective)

theorem swap_extend (h : MvPolynomial α k →ₐ[k] MvPolynomial β k)
    (p : MvPolynomial α (Coeff k)) :
    commAlgEquiv k β Index (extend h p) =
      MvPolynomial.map h.toRingHom (commAlgEquiv k α Index p) :=
  (commAlgEquiv k β Index).apply_symm_apply _

theorem extend_map (h : MvPolynomial α k →ₐ[k] MvPolynomial β k) (p : MvPolynomial α k) :
    extend h (MvPolynomial.map C p) = MvPolynomial.map C (h p) := by
  apply (commAlgEquiv k β Index).injective
  simp only [swap_extend, swap_map, map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

theorem extend_C (h : MvPolynomial α k →ₐ[k] MvPolynomial β k) (c : Coeff k) :
    extend h (C c) = C c := by
  apply (commAlgEquiv k β Index).injective
  rw [swap_extend, commAlgEquiv_C, commAlgEquiv_C, MvPolynomial.map_map]
  have hc : h.toRingHom.comp (C : k →+* MvPolynomial α k) = C :=
    RingHom.ext (fun a => h.commutes a)
  rw [hc]

theorem map_extend_specialize (h : MvPolynomial α k →ₐ[k] MvPolynomial β k)
    (ε : Coeff k →+* k) (hc : ε.comp C = RingHom.id k) (p : MvPolynomial α (Coeff k)) :
    MvPolynomial.map ε (extend h p) = h (MvPolynomial.map ε p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [extend_C, map_C, map_C]; exact (h.commutes _).symm
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X p j hp =>
    have x : extend h (X j) = MvPolynomial.map C (h (X j)) := by
      simpa only [MvPolynomial.map_X] using extend_map h (X j)
    simp only [map_mul, hp, x, MvPolynomial.map_map, hc, MvPolynomial.map_id, MvPolynomial.map_X]

private theorem ker_map_polynomial {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) :
    RingHom.ker (MvPolynomial.map (σ := Index) φ) =
      (RingHom.ker φ).map (MvPolynomial.C : A →+* MvPolynomial Index A) := by
  classical
  apply le_antisymm
  · intro p hp
    have coeff (v : Index →₀ ℕ) : p.coeff v ∈ RingHom.ker φ := by
      have eqn := congrArg (fun f : MvPolynomial Index B => f.coeff v) (RingHom.mem_ker.mp hp)
      apply RingHom.mem_ker.mpr
      simpa only [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using eqn
    rw [← p.support_sum_monomial_coeff]
    apply Ideal.sum_mem
    intro v hv
    have hC := Ideal.mem_map_of_mem (MvPolynomial.C : A →+* MvPolynomial Index A) (coeff v)
    simpa only [C_mul_monomial, mul_one] using
      ((RingHom.ker φ).map (MvPolynomial.C : A →+* MvPolynomial Index A)).mul_mem_right
        (MvPolynomial.monomial v (1 : A)) hC
  · apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change MvPolynomial.map φ (C a) = 0
    rw [map_C, RingHom.mem_ker.mp ha, map_zero]

theorem ker_extend (h : MvPolynomial α k →ₐ[k] MvPolynomial β k) :
    RingHom.ker (extend h) = (RingHom.ker h.toRingHom).map
      (MvPolynomial.map (C : k →+* Coeff k)) := by
  let swap := (commAlgEquiv k α Index).toRingEquiv.toRingHom
  have same : RingHom.ker (extend h) = (RingHom.ker (MvPolynomial.map (σ := Index) h.toRingHom)).comap swap := by
    ext p
    change extend h p = 0 ↔ MvPolynomial.map h.toRingHom (commAlgEquiv k α Index p) = 0
    constructor
    · intro e
      exact (swap_extend h p).symm.trans ((congrArg (commAlgEquiv k β Index) e).trans
        (map_zero (commAlgEquiv k β Index)))
    · intro e
      apply (commAlgEquiv k β Index).injective
      exact ((swap_extend h p).trans e).trans (map_zero (commAlgEquiv k β Index)).symm
  have composite : swap.comp (MvPolynomial.map (C : k →+* Coeff k)) = C :=
    RingHom.ext (swap_map (k := k) (α := α))
  let I := (RingHom.ker h.toRingHom).map (MvPolynomial.map (C : k →+* Coeff k))
  have right : I.map swap = (RingHom.ker h.toRingHom).map C := by
    change ((RingHom.ker h.toRingHom).map (MvPolynomial.map (C : k →+* Coeff k))).map swap = _
    rw [Ideal.map_map, composite]
  rw [same, ker_map_polynomial, ← right]
  exact Ideal.comap_map_of_bijective swap (commAlgEquiv k α Index).bijective

end PolynomialExtension
end
end FanoThreefolds.PanelE.GenusNine.Existence
