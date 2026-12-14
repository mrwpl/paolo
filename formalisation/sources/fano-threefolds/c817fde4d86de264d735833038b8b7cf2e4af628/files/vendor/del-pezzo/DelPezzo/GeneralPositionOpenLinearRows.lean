import DelPezzo.GeneralPositionOpenRank
import StacksFrontier.AlgebraicGeometry.ProjectiveChart.Dehomogenization
import StacksFrontier.RingTheory.MvPolynomial.HomogeneousBasis
import Mathlib.Algebra.MvPolynomial.PDeriv

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.ProjectiveChart (dehomCoeff dehomCoeff_eq_aeval)

universe u v

namespace DelPezzo.PlaneConfiguration
noncomputable section
variable (k : Type u) [Field k]

private abbrev FormMonomials (d : ℕ) := {m : Fin 3 →₀ ℕ | m.degree = d}

private instance monomialFintype (d : ℕ) : Fintype (FormMonomials d) :=
  (Finsupp.finite_of_degree_eq (σ := Fin 3) d).fintype

variable {W : Scheme.{u}} {I : Type v} [Fintype I]

/-- The columns of this evaluation matrix run over the complete monomial basis
of degree-d ternary forms. Its rows can vary over an arbitrary scheme. -/
def formRankOpen (s : W ⟶ base k) (d : ℕ) (A : I → polyGrading k 2 d → Γ(W, ⊤)) : W.Opens := by
  classical
  exact injectiveRankOpen s (fun i (j : FormMonomials d) =>
    A i (basisHomogeneousSubmodule (Fin 3) k d j))

theorem mem_formRankOpen (s : W ⟶ base k) (d : ℕ) (A : I → polyGrading k 2 d → Γ(W, ⊤))
    (t : base k ⟶ W) (ht : t ≫ s = 𝟙 _) (L : I → polyGrading k 2 d →ₗ[k] k)
    (hL : ∀ i F, pointEval t (A i F) = L i F) :
    t (IsLocalRing.closedPoint k) ∈ formRankOpen k s d A ↔
      ∀ F : polyGrading k 2 d, (∀ i, L i F = 0) → F = 0 := by
  classical
  let b := basisHomogeneousSubmodule (Fin 3) k d
  let M : Matrix I (FormMonomials d) Γ(W, ⊤) := fun i j => A i (b j)
  let N := M.map (pointEval t)
  change t (IsLocalRing.closedPoint k) ∈ injectiveRankOpen s M ↔ _
  rw [mem_injectiveRankOpen s M t ht]
  change Function.Injective N.mulVec ↔ _
  have row (x : FormMonomials d → k) (i : I) : N.mulVec x i = L i (b.equivFun.symm x) := by
    rw [Module.Basis.equivFun_symm_apply, map_sum]
    change ∑ j, pointEval t (A i (b j)) * x j = ∑ j, L i (x j • b j)
    exact Finset.sum_congr rfl fun j _ => by rw [hL, map_smul]; exact mul_comm _ _
  constructor
  · intro hinj F hF
    apply b.equivFun.injective
    rw [map_zero]
    apply hinj
    funext i
    simp only [row, b.equivFun.symm_apply_apply, hF i, map_zero]
  · intro h x y hxy
    apply b.equivFun.symm.injective
    apply sub_eq_zero.mp
    apply h
    intro i
    rw [map_sub, ← row, ← row, hxy, sub_self]

private def affineForm (i : Fin 3) (d : ℕ) :
    polyGrading k 2 d →ₗ[k] MvPolynomial (Fin 2) k :=
  let h : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 2) k :=
    aeval (fun j => (finSuccEquiv' i j).elim 1 X)
  h.toLinearMap.comp (polyGrading k 2 d).subtype

/-- Value of the dehomogenized ternary form at the affine pair. -/
def valueRow {d : ℕ} (i : Fin 3) (a : Fin 2 → k) : polyGrading k 2 d →ₗ[k] k :=
  (aeval a).toLinearMap.comp (affineForm k i d)

@[simp] theorem valueRow_apply {d : ℕ} (i : Fin 3) (a : Fin 2 → k) (F : polyGrading k 2 d) :
    valueRow k i a F = eval a (dehomCoeff k i F.1) := by
  rw [dehomCoeff_eq_aeval]
  rfl

/-- Value of one of the two first affine partial derivatives in the chosen chart. -/
def partialRow {d : ℕ} (i : Fin 3) (a : Fin 2 → k) (j : Fin 2) : polyGrading k 2 d →ₗ[k] k :=
  (aeval a).toLinearMap.comp ((pderiv j).toLinearMap.comp (affineForm k i d))

@[simp] theorem partialRow_apply {d : ℕ} (i : Fin 3) (a : Fin 2 → k) (j : Fin 2)
    (F : polyGrading k 2 d) : partialRow k i a j F = eval a (pderiv j (dehomCoeff k i F.1)) := by
  rw [dehomCoeff_eq_aeval]
  rfl

end
end DelPezzo.PlaneConfiguration
