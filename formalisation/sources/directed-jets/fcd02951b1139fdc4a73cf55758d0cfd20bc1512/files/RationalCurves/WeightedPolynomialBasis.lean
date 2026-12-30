import RationalCurves.WeightedMonomials
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Local frames for the weighted polynomial module

Version 13, lines 63–75 and 85. In a frame the fibre coordinates are
polynomial indeterminates. This module identifies the actual homogeneous
submodule and its basis, including over rings of functions.
-/

open MvPolynomial Module

namespace RationalCurves.Weights
noncomputable section
variable {k r m : ℕ} [NeZero k] (W : Weights k)

def block (r : ℕ) (x : Index k r) : ℕ := W.w x.1

def multi (M : W.Mon r m) : Index k r →₀ ℕ := Finsupp.equivFunOnFinite.symm M.exp

theorem multi_apply (M : W.Mon r m) (x : Index k r) : W.multi M x = M.exp x := rfl

theorem weight_finsupp (d : Index k r →₀ ℕ) :
    Finsupp.weight (W.block r) d = W.weight d := by
  simp only [Finsupp.weight_eq_sum, smul_eq_mul, weight, block, mul_comm]

theorem multi_weight (M : W.Mon r m) : Finsupp.weight (W.block r) (W.multi M) = m := by
  rw [W.weight_finsupp]
  exact M.total

def monIndex (r m : ℕ) :
    W.Mon r m ≃ {d : Index k r →₀ ℕ | Finsupp.weight (W.block r) d = m} where
  toFun M := ⟨W.multi M, W.multi_weight M⟩
  invFun d := ⟨d.val, (W.weight_finsupp d.val).symm.trans d.property⟩
  left_inv _ := rfl
  right_inv _ := by apply Subtype.ext; apply Finsupp.ext; intro; rfl

variable (R : Type*) [CommRing R]

abbrev space (r m : ℕ) :=
  weightedHomogeneousSubmodule R (W.block r) m

def monomialBasis (r m : ℕ) : Basis (W.Mon r m) R (W.space R r m) :=
  ((basisRestrictSupport R {d | Finsupp.weight (W.block r) d = m}).map
    (LinearEquiv.ofEq _ _ (weightedHomogeneousSubmodule_eq_finsupp_supported R
      (W.block r) m).symm)).reindex (W.monIndex r m).symm

theorem repr_coeff (p : W.space R r m) (M : W.Mon r m) :
    (W.monomialBasis R r m).repr p M = coeff (W.multi M) p.val := by
  unfold monomialBasis
  rw [Basis.repr_reindex_apply]
  rfl

theorem basis_monomial (M : W.Mon r m) :
    (W.monomialBasis R r m M).val = monomial (W.multi M) (1 : R) := by
  classical
  let p : W.space R r m := ⟨monomial (W.multi M) (1 : R),
    isWeightedHomogeneous_monomial _ _ _ (W.multi_weight M)⟩
  suffices W.monomialBasis R r m M = p by exact congrArg Subtype.val this
  apply (W.monomialBasis R r m).repr.injective
  ext N
  rw [Basis.repr_self_apply, W.repr_coeff]
  change _ = coeff (W.multi N) (monomial (W.multi M) (1 : R))
  rw [coeff_monomial]
  have inj : Function.Injective (W.multi (r := r) (m := m)) :=
    fun _ _ h => (W.monIndex r m).injective (Subtype.ext h)
  simp [inj.eq_iff]

theorem space_rank (r m : ℕ) [Nontrivial R] :
    Module.finrank R (W.space R r m) = W.count r m :=
  Module.finrank_eq_card_basis (W.monomialBasis R r m)

end
end RationalCurves.Weights
