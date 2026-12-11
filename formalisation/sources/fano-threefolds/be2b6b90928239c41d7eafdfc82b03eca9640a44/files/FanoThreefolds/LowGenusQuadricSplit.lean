import FanoThreefolds.LowGenusQuadricCoordinates
import FanoThreefolds.LowGenusQuadricNagata
import FanoThreefolds.LowGenusQuadricRemainder
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.AlgebraMap

open MvPolynomial
open scoped Polynomial

namespace FanoThreefolds.PanelE.QuadricFactorial

variable {k ι τ : Type*} [Field k]

def NoTwoProducts (P : MvPolynomial ι k) : Prop :=
  ¬ ∃ l : Fin 4 → homogeneousSubmodule ι k 1,
    P = (l 0).val * (l 1).val + (l 2).val * (l 3).val

theorem noTwoProducts_of_substitution [Fintype ι] [Fintype τ]
    (e : (τ → k) →ₗ[k] (ι → k)) (P : MvPolynomial ι k)
    (h : NoTwoProducts (coordinateSubstitution e P)) : NoTwoProducts P := by
  rintro ⟨l, hl⟩
  let l' (i : Fin 4) : homogeneousSubmodule τ k 1 :=
    ⟨coordinateSubstitution e (l i).val, coordinateSubstitution_homogeneous e (l i).property⟩
  apply h
  refine ⟨l', ?_⟩
  simpa only [l', map_add, map_mul] using congrArg (coordinateSubstitution e) hl

def restIndex (i : ι) : Option (Option ι) := some (some i)

noncomputable def hyperbolicPolynomial (q : MvPolynomial ι k) : MvPolynomial (Option (Option ι)) k :=
  X (some none) * X none + rename restIndex q

private noncomputable def twoVariablesEquiv (ι k : Type*) [Field k] :
    MvPolynomial (Option (Option ι)) k ≃ₐ[k] (MvPolynomial ι k)[X][X] :=
  (optionEquivLeft k (Option ι)).trans (Polynomial.mapAlgEquiv (optionEquivLeft k ι))

private theorem twoVariablesEquiv_rest (q : MvPolynomial ι k) :
    twoVariablesEquiv ι k (rename restIndex q) = Polynomial.C (Polynomial.C q) := by
  have eq : (twoVariablesEquiv ι k).toRingHom.comp (rename restIndex).toRingHom =
      (Polynomial.C : (MvPolynomial ι k)[X] →+* (MvPolynomial ι k)[X][X]).comp Polynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [twoVariablesEquiv]
    · intro i
      simp [twoVariablesEquiv, restIndex]
  exact RingHom.congr_fun eq q

theorem hyperbolicPolynomial_factorial [Finite ι] (q : homogeneousSubmodule ι k 2)
    (h : NoTwoProducts (hyperbolicPolynomial q.val)) :
    IsDomain (MvPolynomial (Option (Option ι)) k ⧸ Ideal.span {hyperbolicPolynomial q.val}) ∧
    UniqueFactorizationMonoid (MvPolynomial (Option (Option ι)) k ⧸
      Ideal.span {hyperbolicPolynomial q.val}) := by
  classical
  letI := Fintype.ofFinite ι
  have primeQ : Prime q.val := prime_quadratic_of_no_linear_product q (by
    rintro ⟨a, b, ab⟩
    apply h
    let c : homogeneousSubmodule (Option (Option ι)) k 1 :=
      ⟨rename restIndex a.val, MvPolynomial.IsHomogeneous.rename_isHomogeneous a.property⟩
    let d : homogeneousSubmodule (Option (Option ι)) k 1 :=
      ⟨rename restIndex b.val, MvPolynomial.IsHomogeneous.rename_isHomogeneous b.property⟩
    let u : homogeneousSubmodule (Option (Option ι)) k 1 := ⟨X (some none), isHomogeneous_X k _⟩
    let v : homogeneousSubmodule (Option (Option ι)) k 1 := ⟨X none, isHomogeneous_X k _⟩
    refine ⟨![u, v, c, d], ?_⟩
    simp [hyperbolicPolynomial, ab, u, v, c, d])
  let e := twoVariablesEquiv ι k
  let F := linearRelation (Polynomial.X : (MvPolynomial ι k)[X]) (Polynomial.C q.val)
  have evaluated : e (hyperbolicPolynomial q.val) = F := by
    rw [hyperbolicPolynomial, map_add, map_mul, twoVariablesEquiv_rest]
    simp [e, twoVariablesEquiv, F, linearRelation]
  let eqv : (MvPolynomial (Option (Option ι)) k ⧸ Ideal.span {hyperbolicPolynomial q.val}) ≃+*
      AdjoinRoot F := Ideal.quotientEquiv _ _ e.toRingEquiv (by
        rw [Ideal.map_span, Set.image_singleton]
        exact congrArg (fun t => Ideal.span {t}) evaluated.symm)
  obtain ⟨dom, ufd⟩ := hyperbolicPair_factorial q.val primeQ
  letI : IsDomain (AdjoinRoot F) := dom
  exact ⟨MulEquiv.isDomain (AdjoinRoot F) eqv.toMulEquiv,
    eqv.symm.toMulEquiv.uniqueFactorizationMonoid ufd⟩

end FanoThreefolds.PanelE.QuadricFactorial
