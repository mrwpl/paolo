import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

section
namespace FanoThreefolds.PanelB

/-- A degree-one test on a cyclic Picard group both detects every class and
identifies the specified polarization as an integral generator. -/
theorem cyclic_polarization_detected_by_one {P : Type*} [AddCommGroup P]
    (g h : P) (cyclic : Function.Surjective (zmultiplesHom P g))
    (deg : P →+ ℤ) (one : deg h = 1) :
    Function.Bijective (zmultiplesHom P h) ∧ Function.Injective deg := by
  obtain ⟨m,hm⟩ := cyclic h
  change m • g = h at hm
  have prod : m * deg g = 1 := by
    have t := congrArg (fun x : P => deg x) hm
    rw [map_zsmul, one, zsmul_eq_mul, Int.cast_id] at t
    exact t
  have ne : deg g ≠ 0 := by intro z; simp [z] at prod
  have inj : Function.Injective deg := by
    intro x y e
    obtain ⟨a,ha⟩ := cyclic x
    obtain ⟨b,hb⟩ := cyclic y
    change a • g = x at ha
    change b • g = y at hb
    rw [← ha, ← hb, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_id, Int.cast_id] at e
    exact ha.symm.trans ((congrArg (fun n : ℤ => n • g) (mul_right_cancel₀ ne e)).trans hb)
  have value (a : ℤ) : deg (a • h) = a := by
    rw [map_zsmul, one, zsmul_eq_mul, Int.cast_id, mul_one]
  refine ⟨⟨?_, ?_⟩, inj⟩
  · intro a b hab
    change a • h = b • h at hab
    exact (value a).symm.trans ((congrArg (fun x : P => deg x) hab).trans (value b))
  · intro x
    exact ⟨deg x, inj (value (deg x))⟩

end FanoThreefolds.PanelB
end

section
open MvPolynomial

namespace FanoThreefolds.PanelB

/-- A two-by-two minor supported on four distinct chart variables is irreducible.
The statement allows additional free chart variables. -/
theorem irreducible_generic_minor {k σ : Type*} [Field k] (a b c d : σ)
    (ba : b ≠ a) (bc : b ≠ c) (bd : b ≠ d) (ac : a ≠ c) (ad : a ≠ d) :
    Irreducible (X a * X b - X c * X d : MvPolynomial σ k) := by
  classical
  rw [sub_eq_add_neg]
  apply MvPolynomial.irreducible_mul_X_add
  · exact X_ne_zero _
  · simpa using ba
  · rw [vars_neg]
    intro h
    have mem := MvPolynomial.vars_mul (X c : MvPolynomial σ k) (X d) h
    simpa [bc, bd] using mem
  · apply (MvPolynomial.X_prime (i := a) (R := k)).irreducible.isRelPrime_iff_not_dvd.mpr
    simp [MvPolynomial.X_dvd_mul_iff, ac, ad]

end FanoThreefolds.PanelB
end

section
open scoped Pointwise
universe u v

namespace FanoThreefolds.PanelB

/-- The quadratics in a codimension-one space of affine linear coordinate
functions span a finite algebra when those coordinates generate it. This also
applies to nonreduced finite schemes. -/
theorem quadratics_of_codimension_one_coordinates {k : Type u} [Field k]
    {A : Type v} [CommRing A] [Algebra k A] [FiniteDimensional k A]
    (W : Submodule k A) (oneW : (1 : A) ∈ W)
    (codim : Module.finrank k W + 1 = Module.finrank k A)
    (generate : Algebra.adjoin k (W : Set A) = ⊤) : W * W = ⊤ := by
  classical
  have le : W ≤ W * W := by
    intro x hx
    simpa only [mul_one] using Submodule.mul_mem_mul hx oneW
  by_contra h
  have bound := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h)
  rw [finrank_top] at bound
  have self : W = W * W := Submodule.eq_of_le_of_finrank_le le (by omega)
  let B := W.toSubalgebra oneW (fun x y hx hy => self.symm ▸
    (Submodule.mul_mem_mul hx hy : x * y ∈ W * W))
  have all : (⊤ : Subalgebra k A) ≤ B := by
    rw [← generate]
    exact Algebra.adjoin_le (S := B) (fun _ hx => hx)
  have wt : W = ⊤ := eq_top_iff.mpr (fun x _ =>
    all (show x ∈ (⊤ : Subalgebra k A) from trivial))
  exact h (top_unique (wt.ge.trans le))

end FanoThreefolds.PanelB
end
