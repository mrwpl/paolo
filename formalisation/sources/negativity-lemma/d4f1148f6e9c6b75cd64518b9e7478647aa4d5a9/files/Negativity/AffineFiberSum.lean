import Negativity.CurveFiberCoheight

/-! Reindexing finite algebraic fiber sums by geometric fiber points. -/

noncomputable section

open AlgebraicGeometry

namespace Negativity

universe u

/-- Reindex any finite sum over primes above an affine target point by
the corresponding geometric points of that fiber. -/
theorem affineChart_primesOver_sum_eq_fiber
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) (hU : IsAffineOpen U)
    (V : X.Opens) (hV : IsAffineOpen V)
    (hVU : V ≤ f ⁻¹ᵁ U) (y : U) :
    letI : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U V hVU).hom.toAlgebra
    ∀ (hfinite : ((hU.primeIdealOf y).asIdeal.primesOver Γ(X, V)).Finite)
      (w : ((hU.primeIdealOf y).asIdeal.primesOver Γ(X, V)) → ℕ),
      let E := affineChart_primesOverEquivFiber f U hU V hV hVU y
      letI : Fintype ((hU.primeIdealOf y).asIdeal.primesOver Γ(X, V)) :=
        hfinite.fintype
      letI : Fintype {x : V // f x.1 = y.1} :=
        Fintype.ofEquiv _ E
      (∑ q, w q) = ∑ x, w (E.symm x) := by
  letI : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U V hVU).hom.toAlgebra
  intro hfinite w
  let E := affineChart_primesOverEquivFiber f U hU V hV hVU y
  letI : Fintype ((hU.primeIdealOf y).asIdeal.primesOver Γ(X, V)) :=
    hfinite.fintype
  letI : Fintype {x : V // f x.1 = y.1} := Fintype.ofEquiv _ E
  apply Fintype.sum_equiv E w (fun x => w (E.symm x))
  intro q
  simp

/-- A finite affine chart map has finitely many geometric points above
any point of its target chart. -/
theorem affineChart_fiber_finite_of_finiteRingMap
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) (hU : IsAffineOpen U)
    (V : X.Opens) (hV : IsAffineOpen V)
    (hVU : V ≤ f ⁻¹ᵁ U) (y : U)
    (hfinite : (f.appLE U V hVU).hom.Finite) :
    Finite {x : V // f x.1 = y.1} := by
  letI : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U V hVU).hom.toAlgebra
  letI : Module.Finite Γ(Y, U) Γ(X, V) :=
    (RingHom.finite_algebraMap).mp hfinite
  haveI : Finite ((hU.primeIdealOf y).asIdeal.primesOver Γ(X, V)) :=
    Algebra.QuasiFinite.finite_primesOver (S := Γ(X, V))
      (hU.primeIdealOf y).asIdeal
  exact Finite.of_equiv _
    (affineChart_primesOverEquivFiber f U hU V hV hVU y)

end Negativity
