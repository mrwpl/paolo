import StacksFrontier.AlgebraicGeometry.Variety.Curve.DivisorDegreeTwist
import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheafGeneral
import StacksFrontier.AlgebraicGeometry.TensorSheafSpellingIso.Basic

/-!
The actual Euler degree of an invertible module expressed as a tensor
difference of effective Cartier divisor sheaves is the difference of the
finite zero-scheme section dimensions. This is the numerical part of the
signed divisor comparison, independent of normality of the curve.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace Negativity

attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.TensorSectionNonvanishing.isInvertibleModule_tensorObj

universe u

theorem invertibleCurveDegree_eq_effectiveCartier_difference
    {k : Type u} [Field k] {C : Scheme.{u}}
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hDim : topologicalKrullDim C ≤ 1)
    (N : C.Modules) [Stacks.Ample.IsInvertibleModule C N]
    (E E' : C.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor E]
    [Stacks.Divisors.IsEffectiveCartierDivisor E']
    (e : (N ⊗ Stacks.Divisors.invertibleSheaf' E' : C.Modules) ≅
      Stacks.Divisors.invertibleSheaf' E) :
    letI : Algebra k Γ(E.subscheme, ⊤) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (E.subschemeι ≫ sC).appTop).hom.toAlgebra
    letI : Algebra k Γ(E'.subscheme, ⊤) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (E'.subschemeι ≫ sC).appTop).hom.toAlgebra
    invertibleCurveDegree k sC hDim N =
      (Module.finrank k Γ(E.subscheme, ⊤) : ℤ) -
        (Module.finrank k Γ(E'.subscheme, ⊤) : ℤ) := by
  letI : Algebra k Γ(E.subscheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (E.subschemeι ≫ sC).appTop).hom.toAlgebra
  letI : Algebra k Γ(E'.subscheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (E'.subschemeι ≫ sC).appTop).hom.toAlgebra
  letI : Stacks.Ample.IsInvertibleModule C
      (N ⊗ Stacks.Divisors.invertibleSheaf' E') :=
    Stacks.TensorSectionNonvanishing.isInvertibleModule_tensorObj N
      (Stacks.Divisors.invertibleSheaf' E')
  have hAdd := invertibleCurveDegree_tensorSheaf_eq_add k sC hDim N
    (Stacks.Divisors.modulesInvertibleSheaf E')
  have hTensorSpelling := invertibleCurveDegree_eq_of_iso k sC hDim
    (Stacks.TensorSheafSpellingIso.monoidalTensorIso C N
      (Stacks.Divisors.modulesInvertibleSheaf E'))
  have hAdd' : invertibleCurveDegree k sC hDim
      (N ⊗ Stacks.Divisors.modulesInvertibleSheaf E') =
      invertibleCurveDegree k sC hDim N +
        invertibleCurveDegree k sC hDim
          (Stacks.Divisors.modulesInvertibleSheaf E') :=
    hTensorSpelling.trans hAdd
  have hIso := invertibleCurveDegree_eq_of_iso k sC hDim e
  change invertibleCurveDegree k sC hDim
      (N ⊗ Stacks.Divisors.modulesInvertibleSheaf E') =
    invertibleCurveDegree k sC hDim
      (Stacks.Divisors.modulesInvertibleSheaf E) at hIso
  have hE := invertibleCurveDegree_invertibleSheaf_eq_finrank_globalSections
    k sC hDim E
  have hE' := invertibleCurveDegree_invertibleSheaf_eq_finrank_globalSections
    k sC hDim E'
  change invertibleCurveDegree k sC hDim N =
    (Module.finrank k Γ(E.subscheme, ⊤) : ℤ) -
      (Module.finrank k Γ(E'.subscheme, ⊤) : ℤ)
  rw [← hE, ← hE']
  rw [← hIso, hAdd']
  omega

end Negativity
