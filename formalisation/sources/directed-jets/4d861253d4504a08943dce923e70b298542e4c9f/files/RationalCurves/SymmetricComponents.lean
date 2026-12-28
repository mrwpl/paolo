import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Symmetric components in a frame

We use the degree-n piece of the symmetric algebra of the actual dual
module. The submodule power is intrinsic and independent of the frame.
-/

open Module MvPolynomial
namespace RationalCurves
noncomputable section

variable {r : ℕ} {R T : Type*} [CommRing R] [AddCommGroup T] [Module R T]

abbrev SymIndex (r n : ℕ) := {d : Fin r →₀ ℕ // d.degree = n}

def symPower (R T : Type*) [CommRing R] [AddCommGroup T] [Module R T] (n : ℕ) :
    Submodule R (SymmetricAlgebra R (Dual R T)) :=
  (LinearMap.range (SymmetricAlgebra.ι R (Dual R T))) ^ n

variable (b : Basis (Fin r) R T)

/-- The image of the full dual in the polynomial presentation consists
precisely of the linear forms. -/
theorem dual_generators :
    (LinearMap.range (SymmetricAlgebra.ι R (Dual R T))).map
        (SymmetricAlgebra.equivMvPolynomial b.dualBasis).toLinearEquiv.toLinearMap =
      homogeneousSubmodule (Fin r) R 1 := by
  rw [← Submodule.map_top, ← b.dualBasis.span_eq, Submodule.map_span,
    Submodule.map_span, homogeneousSubmodule_one_eq_span_X, ← Set.range_comp,
    ← Set.range_comp]
  apply congrArg (Submodule.span R)
  apply congrArg Set.range
  funext i
  exact SymmetricAlgebra.equivMvPolynomial_ι_apply b.dualBasis i

theorem symPower_map (n : ℕ) :
    (symPower R T n).map (SymmetricAlgebra.equivMvPolynomial b.dualBasis).toLinearEquiv.toLinearMap =
      homogeneousSubmodule (Fin r) R n := by
  let e := (SymmetricAlgebra.equivMvPolynomial b.dualBasis).toAlgHom
  change Submodule.map e.toLinearMap ((LinearMap.range (SymmetricAlgebra.ι R (Dual R T))) ^ n) = _
  rw [Submodule.map_pow]
  exact (congrArg (fun M : Submodule R (MvPolynomial (Fin r) R) => M ^ n)
    (dual_generators b)).trans (homogeneousSubmodule_one_pow R n)

def symEquiv (n : ℕ) : symPower R T n ≃ₗ[R] homogeneousSubmodule (Fin r) R n :=
  (SymmetricAlgebra.equivMvPolynomial b.dualBasis).toLinearEquiv.ofSubmodules
    _ _ (symPower_map b n)

def homogeneousBasis (r n : ℕ) (R : Type*) [CommRing R] :
    Basis (SymIndex r n) R (homogeneousSubmodule (Fin r) R n) :=
  (basisRestrictSupport R {d : Fin r →₀ ℕ | d.degree = n}).map
    (LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_finsupp_supported (Fin r) R n).symm)

def symBasis (n : ℕ) : Basis (SymIndex r n) R (symPower R T n) :=
  (homogeneousBasis r n R).map (symEquiv b n).symm

theorem symBasis_coeff {n : ℕ} (d : SymIndex r n) :
    (symEquiv b n (symBasis b n d)).val = monomial d.val 1 := by
  rw [symBasis, Basis.map_apply, LinearEquiv.apply_symm_apply]
  classical
  let p : homogeneousSubmodule (Fin r) R n :=
    ⟨monomial d.val 1, isHomogeneous_monomial 1 d.property⟩
  suffices homogeneousBasis r n R d = p by exact congrArg Subtype.val this
  apply (homogeneousBasis r n R).repr.injective
  ext d'
  rw [Basis.repr_self_apply]
  change _ = coeff d'.val (monomial d.val (1 : R))
  rw [coeff_monomial]
  by_cases h : d = d'
  · subst d'
    simp
  · have hne : d.val ≠ d'.val := fun e => h (Subtype.ext e)
    simp [h, hne]

end
end RationalCurves
