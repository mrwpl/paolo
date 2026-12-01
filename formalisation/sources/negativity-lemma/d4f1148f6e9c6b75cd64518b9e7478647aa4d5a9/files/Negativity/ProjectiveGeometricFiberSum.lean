import Negativity.ResidueDegreeScalarBridge

/-! Reindexing the genuine finite-map zero-fiber inertia sum by
geometric source points and their structural residue degrees. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

theorem zeroFiber_inertiaSum_eq_residueDegreeSum
    {k : Type u} [Field k] (C : Scheme.{u})
    (sC : C ⟶ Spec (.of k)) (f : C ⟶ projectiveLine k)
    (hbase : f ≫ projectiveLineStructureMap k = sC)
    (hT : IsAffineOpen
      (Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)))
    (y : Proj.basicOpen (standardGrading k) (MvPolynomial.X 0))
    (hy : (hT.primeIdealOf y).asIdeal = projectiveZeroIdeal k)
    (V : C.Opens) (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 0))
    (hfinite : (let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
      letI : Algebra Γ(projectiveLine k, T) Γ(C, V) :=
        (f.appLE T V e).hom.toAlgebra
      ((hT.primeIdealOf y).asIdeal.primesOver Γ(C, V))).Finite)
    (w : (let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
      letI : Algebra Γ(projectiveLine k, T) Γ(C, V) :=
        (f.appLE T V e).hom.toAlgebra
      ((hT.primeIdealOf y).asIdeal.primesOver Γ(C, V))) → ℕ) :
    let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
    letI : Algebra Γ(projectiveLine k, T) Γ(C, V) :=
      (f.appLE T V e).hom.toAlgebra
    let E := affineChart_primesOverEquivFiber f T hT V hV e y
    letI : Fintype ((hT.primeIdealOf y).asIdeal.primesOver Γ(C, V)) :=
      hfinite.fintype
    letI : Fintype {x : V // f x.1 = y.1} := Fintype.ofEquiv _ E
    (∑ q, w q * q.1.inertiaDeg Γ(projectiveLine k, T)) =
      ∑ x, w (E.symm x) * sC.residueDegree x.1 := by
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
  letI : Algebra Γ(projectiveLine k, T) Γ(C, V) :=
    (f.appLE T V e).hom.toAlgebra
  let E := affineChart_primesOverEquivFiber f T hT V hV e y
  letI : Fintype ((hT.primeIdealOf y).asIdeal.primesOver Γ(C, V)) :=
    hfinite.fintype
  letI : Fintype {x : V // f x.1 = y.1} := Fintype.ofEquiv _ E
  apply Fintype.sum_equiv E
    (fun q => w q * q.1.inertiaDeg Γ(projectiveLine k, T))
    (fun x => w (E.symm x) * sC.residueDegree x.1)
  intro q
  let x := (E q).1
  have hq : (hV.primeIdealOf x).asIdeal = q.1 :=
    affineChart_primesOverEquivFiber_primeIdeal f T hT V hV e y q
  have hp : projectiveZeroIdeal k = (hV.primeIdealOf x).asIdeal.comap
      (f.appLE T V e).hom := by
    rw [hq, ← hy]
    change (hT.primeIdealOf y).asIdeal = q.1.under Γ(projectiveLine k, T)
    exact q.2.2.over
  have hdeg := projectiveZero_inertiaDeg_eq_residueDegree
    C sC f hbase V hV e x hp
  simpa only [E.symm_apply_apply, hq] using
    congrArg (fun n : ℕ => w q * n) hdeg

theorem infinityFiber_inertiaSum_eq_residueDegreeSum
    {k : Type u} [Field k] (C : Scheme.{u})
    (sC : C ⟶ Spec (.of k)) (f : C ⟶ projectiveLine k)
    (hbase : f ≫ projectiveLineStructureMap k = sC)
    (hT : IsAffineOpen
      (Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)))
    (y : Proj.basicOpen (standardGrading k) (MvPolynomial.X 1))
    (hy : (hT.primeIdealOf y).asIdeal = projectiveInfinityIdeal k)
    (V : C.Opens) (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 1))
    (hfinite : (let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
      letI : Algebra Γ(projectiveLine k, T) Γ(C, V) :=
        (f.appLE T V e).hom.toAlgebra
      ((hT.primeIdealOf y).asIdeal.primesOver Γ(C, V))).Finite)
    (w : (let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
      letI : Algebra Γ(projectiveLine k, T) Γ(C, V) :=
        (f.appLE T V e).hom.toAlgebra
      ((hT.primeIdealOf y).asIdeal.primesOver Γ(C, V))) → ℕ) :
    let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
    letI : Algebra Γ(projectiveLine k, T) Γ(C, V) :=
      (f.appLE T V e).hom.toAlgebra
    let E := affineChart_primesOverEquivFiber f T hT V hV e y
    letI : Fintype ((hT.primeIdealOf y).asIdeal.primesOver Γ(C, V)) :=
      hfinite.fintype
    letI : Fintype {x : V // f x.1 = y.1} := Fintype.ofEquiv _ E
    (∑ q, w q * q.1.inertiaDeg Γ(projectiveLine k, T)) =
      ∑ x, w (E.symm x) * sC.residueDegree x.1 := by
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
  letI : Algebra Γ(projectiveLine k, T) Γ(C, V) :=
    (f.appLE T V e).hom.toAlgebra
  let E := affineChart_primesOverEquivFiber f T hT V hV e y
  letI : Fintype ((hT.primeIdealOf y).asIdeal.primesOver Γ(C, V)) :=
    hfinite.fintype
  letI : Fintype {x : V // f x.1 = y.1} := Fintype.ofEquiv _ E
  apply Fintype.sum_equiv E
    (fun q => w q * q.1.inertiaDeg Γ(projectiveLine k, T))
    (fun x => w (E.symm x) * sC.residueDegree x.1)
  intro q
  let x := (E q).1
  have hq : (hV.primeIdealOf x).asIdeal = q.1 :=
    affineChart_primesOverEquivFiber_primeIdeal f T hT V hV e y q
  have hp : projectiveInfinityIdeal k = (hV.primeIdealOf x).asIdeal.comap
      (f.appLE T V e).hom := by
    rw [hq, ← hy]
    change (hT.primeIdealOf y).asIdeal = q.1.under Γ(projectiveLine k, T)
    exact q.2.2.over
  have hdeg := projectiveInfinity_inertiaDeg_eq_residueDegree
    C sC f hbase V hV e x hp
  simpa only [E.symm_apply_apply, hq] using
    congrArg (fun n : ℕ => w q * n) hdeg


end Negativity
