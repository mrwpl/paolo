import Mathlib.Algebra.Regular.Basic
import Mathlib.RingTheory.Ideal.Maps

universe uA uB uC uD

namespace FanoThreefolds

/-- Ring equivalences in a commutative square transport a surjection and its regular
principal kernel. The transported generator is the inverse image of the given generator. -/
theorem doubleSolid_transport_principal_kernel
    {A : Type uA} {B : Type uB} {C : Type uC} {D : Type uD}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (p : A →+* B) (q : C →+* D) (e : A ≃+* C) (v : B ≃+* D)
    (comm : ∀ a, v (p a) = q (e a)) (onto : Function.Surjective q)
    (t : C) (reg : IsRegular t) (ker : RingHom.ker q = Ideal.span {t}) :
    Function.Surjective p ∧ ∃ a : A, IsRegular a ∧ RingHom.ker p = Ideal.span {a} := by
  have member (x : A) : x ∈ RingHom.ker p ↔ e x ∈ RingHom.ker q := by
    constructor
    · intro hx
      exact RingHom.mem_ker.mpr ((comm x).symm.trans
        ((congrArg v (RingHom.mem_ker.mp hx)).trans v.map_zero))
    · intro hx
      exact RingHom.mem_ker.mpr (v.injective
        ((comm x).trans ((RingHom.mem_ker.mp hx).trans v.map_zero.symm)))
  constructor
  · intro b
    obtain ⟨c, hc⟩ := onto (v b)
    exact ⟨e.symm c, v.injective ((comm (e.symm c)).trans
      ((congrArg q (e.apply_symm_apply c)).trans hc))⟩
  refine ⟨e.symm t, ?_, ?_⟩
  · apply (Commute.isRegular_iff (Commute.all _)).mpr
    intro a b h
    apply e.injective
    apply reg.left
    simpa only [map_mul, e.apply_symm_apply] using congrArg e h
  · ext x
    rw [member x, ker]
    constructor
    · intro hx
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hx
      refine Ideal.mem_span_singleton'.mpr ⟨e.symm c, e.injective ?_⟩
      simpa only [map_mul, e.apply_symm_apply] using hc
    · intro hx
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hx
      refine Ideal.mem_span_singleton'.mpr ⟨e a, ?_⟩
      simpa only [map_mul, e.apply_symm_apply] using congrArg e ha

end FanoThreefolds
