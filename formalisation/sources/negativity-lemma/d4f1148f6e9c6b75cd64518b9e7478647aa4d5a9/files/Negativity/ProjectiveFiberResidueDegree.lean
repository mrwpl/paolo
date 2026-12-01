import Negativity.ResidueWeightBridge

/-! Comparison of actual projective fiber inertia weights with geometric
residue-field degrees on an affine source open. -/

noncomputable section

open AlgebraicGeometry

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

/-- A prime over zero in the actual first Proj chart has inertia degree
equal to the base-field degree of the corresponding geometric source point. -/
theorem projectiveZero_inertiaDeg_eq_geometricFinrank
    {k : Type u} [Field k] (C : Scheme.{u})
    (U : C.Opens) (hU : IsAffineOpen U) (x : U)
    (F : Γ(projectiveLine k,
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)) →+* Γ(C, U))
    (hOver : projectiveZeroIdeal k = (hU.primeIdealOf x).asIdeal.comap F) :
    let R := Γ(projectiveLine k,
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 0))
    let φ : k →+* R :=
      (firstProjectiveChartSectionRingEquiv k).symm.toRingHom.comp Polynomial.C
    letI : Algebra R Γ(C, U) := F.toAlgebra
    letI : Algebra k (C.residueField x) :=
      ((C.evaluation U x x.2).hom.comp (F.comp φ)).toAlgebra
    (hU.primeIdealOf x).asIdeal.inertiaDeg R =
      Module.finrank k (C.residueField x) := by
  let R := Γ(projectiveLine k,
    Proj.basicOpen (standardGrading k) (MvPolynomial.X 0))
  let φ : k →+* R :=
    (firstProjectiveChartSectionRingEquiv k).symm.toRingHom.comp Polynomial.C
  letI : Algebra R Γ(C, U) := F.toAlgebra
  letI : Algebra k (C.residueField x) :=
    ((C.evaluation U x x.2).hom.comp (F.comp φ)).toAlgebra
  let q := (hU.primeIdealOf x).asIdeal
  letI : Algebra k q.ResidueField :=
    ((algebraMap R q.ResidueField).comp φ).toAlgebra
  calc
    q.inertiaDeg R = Module.finrank k q.ResidueField :=
      projectiveZero_inertiaDeg_eq_finrank F q hOver
    _ = Module.finrank k (C.residueField x) :=
      affineOpen_residueField_finrank_eq C U hU x (F.comp φ)

/-- The reciprocal-chart infinity fiber has the same geometric
residue-degree interpretation. -/
theorem projectiveInfinity_inertiaDeg_eq_geometricFinrank
    {k : Type u} [Field k] (C : Scheme.{u})
    (U : C.Opens) (hU : IsAffineOpen U) (x : U)
    (F : Γ(projectiveLine k,
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)) →+* Γ(C, U))
    (hOver : projectiveInfinityIdeal k = (hU.primeIdealOf x).asIdeal.comap F) :
    let R := Γ(projectiveLine k,
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 1))
    let φ : k →+* R :=
      (secondProjectiveChartSectionRingEquiv k).symm.toRingHom.comp Polynomial.C
    letI : Algebra R Γ(C, U) := F.toAlgebra
    letI : Algebra k (C.residueField x) :=
      ((C.evaluation U x x.2).hom.comp (F.comp φ)).toAlgebra
    (hU.primeIdealOf x).asIdeal.inertiaDeg R =
      Module.finrank k (C.residueField x) := by
  let R := Γ(projectiveLine k,
    Proj.basicOpen (standardGrading k) (MvPolynomial.X 1))
  let φ : k →+* R :=
    (secondProjectiveChartSectionRingEquiv k).symm.toRingHom.comp Polynomial.C
  letI : Algebra R Γ(C, U) := F.toAlgebra
  letI : Algebra k (C.residueField x) :=
    ((C.evaluation U x x.2).hom.comp (F.comp φ)).toAlgebra
  let q := (hU.primeIdealOf x).asIdeal
  letI : Algebra k q.ResidueField :=
    ((algebraMap R q.ResidueField).comp φ).toAlgebra
  calc
    q.inertiaDeg R = Module.finrank k q.ResidueField :=
      projectiveInfinity_inertiaDeg_eq_finrank F q hOver
    _ = Module.finrank k (C.residueField x) :=
      affineOpen_residueField_finrank_eq C U hU x (F.comp φ)

end Negativity
