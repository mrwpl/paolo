import Negativity.ProjectiveChartRank

/-! Equal weighted lengths for fibers in different affine charts of one
finite dominant integral-curve map to the actual projective line. -/

noncomputable section

open AlgebraicGeometry

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

private local instance {k : Type u} [Field k] : IsIntegral (projectiveLine k) :=
  projectiveLine_isIntegral k

/-- Weighted local quotient lengths over any prime in the first chosen
chart equal those over any prime in the second chosen chart. In particular,
the two charts may later be specialized to the zero and infinity fibers. -/
theorem finiteDominant_projectiveLine_two_weighted_fibers_eq
    {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (f : C ⟶ projectiveLine k) [IsFinite f]
    (hmap : f.base (genericPoint C) = genericPoint (projectiveLine k))
    (i j : Fin 2)
    (pi : Ideal Γ(projectiveLine k,
      Proj.basicOpen (standardGrading k) (MvPolynomial.X i))) [pi.IsPrime]
    (pj : Ideal Γ(projectiveLine k,
      Proj.basicOpen (standardGrading k) (MvPolynomial.X j))) [pj.IsPrime] :
    let Ui := Proj.basicOpen (standardGrading k) (MvPolynomial.X i)
    let Uj := Proj.basicOpen (standardGrading k) (MvPolynomial.X j)
    let Ri := Γ(projectiveLine k, Ui)
    let Rj := Γ(projectiveLine k, Uj)
    let Si := Γ(C, f ⁻¹ᵁ Ui)
    let Sj := Γ(C, f ⁻¹ᵁ Uj)
    letI : Algebra Ri Si := (f.app Ui).hom.toAlgebra
    letI : Algebra Rj Sj := (f.app Uj).hom.toAlgebra
    letI : Module.Finite Ri Si :=
      (RingHom.finite_algebraMap).mp (finiteMap_projectiveChart_ring_finite f i)
    letI : Module.Finite Rj Sj :=
      (RingHom.finite_algebraMap).mp (finiteMap_projectiveChart_ring_finite f j)
    letI : Fintype (pi.primesOver Si) :=
      (Algebra.QuasiFinite.finite_primesOver (S := Si) pi).fintype
    letI : Fintype (pj.primesOver Sj) :=
      (Algebra.QuasiFinite.finite_primesOver (S := Sj) pj).fintype
    (∑ q : pi.primesOver Si,
      (Module.length (Localization.AtPrime q.1)
        (Localization.AtPrime q.1 ⧸
          pi.map (algebraMap Ri (Localization.AtPrime q.1)))).toNat *
        q.1.inertiaDeg Ri) =
    (∑ q : pj.primesOver Sj,
      (Module.length (Localization.AtPrime q.1)
        (Localization.AtPrime q.1 ⧸
          pj.map (algebraMap Rj (Localization.AtPrime q.1)))).toNat *
        q.1.inertiaDeg Rj) := by
  dsimp only
  rw [finiteMap_projectiveChart_weighted_fiber_length f i hmap pi,
    finiteMap_projectiveChart_weighted_fiber_length f j hmap pj]
  exact finiteDominant_projectiveChart_moduleFinrank_eq f hmap i j

end Negativity
