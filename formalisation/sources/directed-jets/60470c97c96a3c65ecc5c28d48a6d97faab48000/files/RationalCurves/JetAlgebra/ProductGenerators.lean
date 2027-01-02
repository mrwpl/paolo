import RationalCurves.JetAlgebra.DoubleFactor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Span.Basic

/-! Explicit product generators of the double-filtration factors.
The p high generators and i radial generators are kept as actual words,
so that their eventual line-bundle twist is precisely A^(-p-2i).
This file proves algebraic generation, not that geometric twist statement.
-/

open scoped Pointwise
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {R α β : Type*} [CommRing R]

def generatorWord (u : α → R) (p : ℕ) (a : Fin p → α) : R := ∏ q, u (a q)

theorem span_generatorWords (u : α → R) (p : ℕ) :
    Ideal.span (Set.range (generatorWord u p)) = (Ideal.span (Set.range u))^p := by
  classical
  induction p with
  | zero =>
    have he : Set.range (generatorWord u 0) = {1} := by
      ext x
      simp [generatorWord,eq_comm]
    rw [he,pow_zero,Ideal.span_singleton_one,Ideal.one_eq_top]
  | succ p ih =>
    have he : Set.range (generatorWord u (p+1)) =
        Set.range u * Set.range (generatorWord u p) := by
      ext x
      constructor
      · rintro ⟨a,rfl⟩
        refine ⟨u (a 0),⟨a 0,rfl⟩,generatorWord u p (fun q => a q.succ),⟨_,rfl⟩,?_⟩
        simp [generatorWord,Fin.prod_univ_succ]
      · rintro ⟨x,⟨a,rfl⟩,y,⟨b,rfl⟩,rfl⟩
        exact ⟨Fin.cons a b,by simp [generatorWord,Fin.prod_univ_succ]⟩
    rw [he,← Ideal.span_mul_span,ih,← pow_succ']

def mixedWord (u : α → R) (v : β → R) (p i : ℕ) (a : (Fin p → α) × (Fin i → β)) : R :=
  generatorWord u p a.1 * generatorWord v i a.2

theorem span_mixedWords (u : α → R) (v : β → R) (p i : ℕ) :
    Ideal.span (Set.range (mixedWord u v p i)) =
      (Ideal.span (Set.range u))^p * (Ideal.span (Set.range v))^i := by
  have he : Set.range (mixedWord u v p i) =
      Set.range (generatorWord u p) * Set.range (generatorWord v i) := by
    ext x
    constructor
    · rintro ⟨⟨a,b⟩,rfl⟩
      exact ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩
    · rintro ⟨x,⟨a,rfl⟩,y,⟨b,rfl⟩,rfl⟩
      exact ⟨(a,b),rfl⟩
  rw [he,← Ideal.span_mul_span,span_generatorWords,span_generatorWords]

variable (I J : Ideal R) (u : α → R) (v : β → R)
  (hI : Ideal.span (Set.range u) = I) (hJ : Ideal.span (Set.range v) = J)

def mixedWordIn (p i : ℕ) (a : (Fin p → α) × (Fin i → β)) : I^p * J^i :=
  ⟨mixedWord u v p i a,by
    rw [← hI,← hJ,← span_mixedWords]
    exact Ideal.subset_span ⟨a,rfl⟩⟩

theorem mixedWordIn_span (p i : ℕ) :
    Submodule.span R (Set.range (mixedWordIn I J u v hI hJ p i)) = ⊤ := by
  apply Submodule.map_injective_of_injective (I^p * J^i).injective_subtype
  rw [Submodule.map_span,Submodule.map_subtype_top,← Set.range_comp]
  change Ideal.span (Set.range (mixedWord u v p i)) = I^p * J^i
  rw [span_mixedWords,hI,hJ]

def doubleWord (p i : ℕ) (a : (Fin p → α) × (Fin i → β)) : doubleFactor I J p i :=
  doubleProductMap I J p i (mixedWordIn I J u v hI hJ p i a)

theorem doubleWord_span (p i : ℕ) :
    Submodule.span R (Set.range (doubleWord I J u v hI hJ p i)) = ⊤ := by
  rw [show Set.range (doubleWord I J u v hI hJ p i) =
    (doubleProductMap I J p i) '' Set.range (mixedWordIn I J u v hI hJ p i) from
      Set.range_comp _ _]
  rw [← Submodule.map_span,mixedWordIn_span,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (doubleProductMap_surjective I J p i)

theorem doubleWord_radial_span (p i : ℕ) :
    letI := doubleFactorRadialModule I J p i
    Submodule.span (R ⧸ (I ⊔ J)) (Set.range (doubleWord I J u v hI hJ p i)) = ⊤ := by
  let := doubleFactorRadialModule I J p i
  have : IsScalarTower R (R ⧸ (I ⊔ J)) (doubleFactor I J p i) :=
    (doubleFactor_annihilated I J p i).isScalarTower
  apply top_unique
  intro x _
  apply Submodule.span_le_restrictScalars R (R ⧸ (I ⊔ J)) _
  rw [doubleWord_span]
  trivial

end
end RationalCurves.JetAlgebra
