import FanoThreefolds.PanelBLinearSubstitution
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Localization.AtPrime.Basic

open MvPolynomial IsLocalRing

universe u
namespace FanoThreefolds.PanelE.QuadricNet

/-- At the polynomial origin the class modulo its squared maximal ideal is the
constant plus the genuine homogeneous linear component. -/
theorem firstJet_remainder {k ι : Type*} [Field k] (a : MvPolynomial ι k) :
    C (a.coeff 0) + homogeneousComponent 1 a - a ∈ idealOfVars ι k ^ 2 := by
  classical
  apply (mem_pow_idealOfVars_iff' 2 _).mpr
  intro d hd
  rcases (by omega : d.degree = 0 ∨ d.degree = 1) with zero | one
  · have dz := (Finsupp.degree_eq_zero_iff d).mp zero
    subst d
    simp [coeff_homogeneousComponent]
  · have dn : d ≠ 0 := fun z => by simp [z] at one
    simp [coeff_homogeneousComponent,one,coeff_C_of_ne_zero dn]

private theorem square_linear_part {k ι : Type*} [Field k] {a : MvPolynomial ι k}
    (h : a ∈ idealOfVars ι k ^ 2) : homogeneousComponent 1 a = 0 := by
  classical
  ext d
  rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split_ifs with eq
  · exact (mem_pow_idealOfVars_iff' 2 a).mp h d (by omega)
  · rfl

/-- The codimension of the first jets of all affine equations in six variables
is computed on the actual two-jet quotient of their ideal at the origin. -/
theorem rank_linear_parts_of_four_jets {k : Type u} [Field k]
    (p : Ideal (MvPolynomial (Fin 6) k)) (atZero : ∀ a ∈ p, a.coeff 0 = 0)
    (four : Module.finrank k (MvPolynomial (Fin 6) k ⧸ (p ⊔ idealOfVars (Fin 6) k ^ 2)) = 4) :
    Module.finrank k ((p.restrictScalars k).map (homogeneousComponent 1)) = 3 := by
  classical
  let S := MvPolynomial (Fin 6) k
  let V := homogeneousSubmodule (Fin 6) k 1
  let J : Ideal S := p ⊔ idealOfVars (Fin 6) k ^ 2
  have fromP : p ≤ J := le_sup_left
  have fromSquare : idealOfVars (Fin 6) k ^ 2 ≤ J := le_sup_right
  let T := S ⧸ J
  let W := (p.restrictScalars k).map (homogeneousComponent 1)
  letI : Module.Finite k V := Module.Finite.of_basis (PanelB.LinearSection.variableBasis k 5)
  have dimV : Module.finrank k V = 6 := by
    simpa using Module.finrank_eq_card_basis (PanelB.LinearSection.variableBasis k 5)
  have lc (v : V) : v.val.coeff 0 = 0 := v.property.coeff_eq_zero (by simp)
  have properties {a : S} (ha : a ∈ J) : a.coeff 0 = 0 ∧ homogeneousComponent 1 a ∈ W := by
    obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp ha
    have cc : c.coeff 0 = 0 := (mem_pow_idealOfVars_iff' 2 c).mp hc 0 (by simp)
    refine ⟨?_,?_⟩
    · change b.coeff 0 + c.coeff 0 = 0
      rw [atZero b hb,cc,add_zero]
    rw [map_add,square_linear_part hc,add_zero]
    exact ⟨b,hb,rfl⟩
  let val : k × V →ₗ[k] S := (Algebra.linearMap k S).comp (LinearMap.fst k k V) +
    V.subtype.comp (LinearMap.snd k k V)
  let f : k × V →ₗ[k] T := (Ideal.Quotient.mkₐ k J).toLinearMap.comp val
  have formula (z : k × V) : f z = Ideal.Quotient.mk J (C z.1 + z.2.val) := rfl
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨(a.coeff 0,⟨homogeneousComponent 1 a,homogeneousComponent_mem 1 a⟩),?_⟩
    rw [formula]
    exact Ideal.Quotient.eq.mpr (fromSquare (firstJet_remainder a))
  have inJ (z : LinearMap.ker f) : C z.val.1 + z.val.2.val ∈ J :=
    Ideal.Quotient.eq_zero_iff_mem.mp ((formula z.val).symm.trans z.property)
  have firstZero (z : LinearMap.ker f) : z.val.1 = 0 := by
    have h := (properties (inJ z)).1
    change (C z.val.1 : S).coeff 0 + z.val.2.val.coeff 0 = 0 at h
    simpa only [coeff_zero_C,lc,add_zero] using h
  let e := V.subtype.comp ((LinearMap.snd k k V).comp (LinearMap.ker f).subtype)
  have inj : Function.Injective e := by
    intro a b h
    apply Subtype.ext
    exact Prod.ext ((firstZero a).trans (firstZero b).symm) (Subtype.ext h)
  have range : LinearMap.range e = W := by
    apply le_antisymm
    · rintro _ ⟨a,rfl⟩
      have mem := (properties (inJ a)).2
      rw [firstZero a,map_zero,zero_add,homogeneousComponent_eq_self a.val.2.property] at mem
      exact mem
    · rintro _ ⟨a,ha,rfl⟩
      have remainder := firstJet_remainder a
      rw [atZero a ha,map_zero,zero_add] at remainder
      have rel : homogeneousComponent 1 a ∈ J := by
        have sum := J.add_mem (fromSquare remainder) (fromP ha)
        simpa only [sub_add_cancel] using sum
      let z : k × V := (0,⟨homogeneousComponent 1 a,homogeneousComponent_mem 1 a⟩)
      have zero : f z = 0 := by
        rw [formula]
        change Ideal.Quotient.mk J (C 0 + homogeneousComponent 1 a) = 0
        rw [map_zero,zero_add]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr rel
      exact ⟨⟨z,zero⟩,rfl⟩
  have rank := f.finrank_range_add_finrank_ker
  have dk := (LinearEquiv.ofInjective e inj).finrank_eq
  rw [range] at dk
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_prod,dimV,
    CommSemiring.finrank_self] at rank
  change Module.finrank k T = 4 at four
  change Module.finrank k W = 3
  omega

end FanoThreefolds.PanelE.QuadricNet
