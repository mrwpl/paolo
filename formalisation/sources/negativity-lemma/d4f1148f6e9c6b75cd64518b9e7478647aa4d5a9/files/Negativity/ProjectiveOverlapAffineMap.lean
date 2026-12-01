import Negativity.HomogeneousFractionTransition

/-! An actual scheme morphism to the first projective chart from a
degree-zero homogeneous-fraction evaluation. On the reciprocal overlap,
the two evaluations give the same morphism. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

private theorem Xzero_mem_one {k : Type u} [Field k] :
    (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) ∈ standardGrading k 1 := by
  rw [standardGrading, MvPolynomial.homogeneousSubmodule_one_eq_span_X]
  exact Submodule.subset_span ⟨0, rfl⟩

/-- The genuine affine-chart morphism determined by the degree-zero
localization evaluation for `[1:a]`. -/
def firstOverlapAffineMap {k : Type u} [Field k]
    (X : Scheme.{u}) (φ : k →+* Γ(X, ⊤)) (a : Γ(X, ⊤)) :
    X ⟶ projectiveLine k := by
  letI : GradedAlgebra (standardGrading k) := MvPolynomial.gradedAlgebra
  let ev : HomogeneousLocalization.Away (standardGrading k) (MvPolynomial.X 0) →+* Γ(X, ⊤) :=
    awayCoordinateEval (chartCoordinateMap X φ a) 1 (by simp)
  exact X.toSpecΓ ≫
    Spec.map (CommRingCat.ofHom ev) ≫
    (Proj.basicOpenIsoSpec (standardGrading k) (MvPolynomial.X 0)
      Xzero_mem_one (by decide)).inv ≫
    (Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)).ι

/-- The same target-chart construction, now evaluating `[b:1]` and using
`a` as the inverse of its first coordinate. -/
def secondOverlapAffineMap {k : Type u} [Field k]
    (X : Scheme.{u}) (φ : k →+* Γ(X, ⊤))
    (a b : Γ(X, ⊤)) (hab : a * b = 1) :
    X ⟶ projectiveLine k := by
  letI : GradedAlgebra (standardGrading k) := MvPolynomial.gradedAlgebra
  let ev : HomogeneousLocalization.Away (standardGrading k) (MvPolynomial.X 0) →+* Γ(X, ⊤) :=
    awayCoordinateEval (reverseChartCoordinateMap X φ b) a
      (by simpa [mul_comm] using hab)
  exact X.toSpecΓ ≫
    Spec.map (CommRingCat.ofHom ev) ≫
    (Proj.basicOpenIsoSpec (standardGrading k) (MvPolynomial.X 0)
      Xzero_mem_one (by decide)).inv ≫
    (Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)).ι

/-- The two reciprocal coordinate evaluations define equal actual scheme
morphisms into the projective line through its `D₊(X₀)` chart. -/
theorem firstOverlapAffineMap_eq_second {k : Type u} [Field k]
    (X : Scheme.{u}) (φ : k →+* Γ(X, ⊤))
    (a b : Γ(X, ⊤)) (hab : a * b = 1) :
    firstOverlapAffineMap X φ a = secondOverlapAffineMap X φ a b hab := by
  unfold firstOverlapAffineMap secondOverlapAffineMap
  letI : GradedAlgebra (standardGrading k) := MvPolynomial.gradedAlgebra
  exact congrArg (fun ev : HomogeneousLocalization.Away (standardGrading k)
    (MvPolynomial.X 0) →+* Γ(X, ⊤) =>
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ev) ≫
        (Proj.basicOpenIsoSpec (standardGrading k) (MvPolynomial.X 0)
          Xzero_mem_one (by decide)).inv ≫
        (Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)).ι)
    (awayCoordinateEval_first_eq_second X φ a b hab)

/-- The equality instantiated on the actual overlap of the two regular
loci of a nonzero rational function. -/
theorem rationalOverlapAffineMaps_eq {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C]
    (sC : C ⟶ Spec (.of k)) (f : C.functionField) (hf : f ≠ 0) :
    let U := rationalRegularLocus C f
    let V := rationalRegularLocus C f⁻¹
    let W := U ⊓ V
    let a := W.topIso.inv
      (C.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op
        (rationalRegularSection C f))
    let b := W.topIso.inv
      (C.presheaf.map (homOfLE (inf_le_right : W ≤ V)).op
        (rationalRegularSection C f⁻¹))
    firstOverlapAffineMap W.toScheme (baseRingHomOnOpen sC W) a =
      secondOverlapAffineMap W.toScheme (baseRingHomOnOpen sC W)
        a b (rationalChartCoordinates_mul_eq_one C f hf) := by
  exact firstOverlapAffineMap_eq_second _ _ _ _
    (rationalChartCoordinates_mul_eq_one C f hf)

end Negativity
