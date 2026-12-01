import Negativity.FiniteMapDegreeSemanticCurveFiber
import Negativity.AffineFiberPrimeBridge

/-! Residue-degree tower identity for finite curve maps. This is the
algebraic weight conversion from inertia degree over a target closed
point to degree over the ground field. -/

noncomputable section

namespace Negativity

theorem finiteMap_inertiaDeg_mul_residueFinrank
    (k R S : Type*) [Field k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra R S] [Algebra k S]
    [IsScalarTower k R S]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    [q.LiesOver p] :
    letI : Algebra k p.ResidueField :=
      ((algebraMap R p.ResidueField).comp (algebraMap k R)).toAlgebra
    letI : Algebra k q.ResidueField :=
      ((algebraMap R q.ResidueField).comp (algebraMap k R)).toAlgebra
    q.inertiaDeg R * Module.finrank k p.ResidueField =
      Module.finrank k q.ResidueField := by
  letI : Algebra k p.ResidueField :=
    ((algebraMap R p.ResidueField).comp (algebraMap k R)).toAlgebra
  letI : Algebra k q.ResidueField :=
    ((algebraMap R q.ResidueField).comp (algebraMap k R)).toAlgebra
  letI := Localization.AtPrime.algebraOfLiesOver p q
  haveI : IsScalarTower k p.ResidueField q.ResidueField :=
    IsScalarTower.of_algebraMap_eq' (by
      ext a
      exact IsScalarTower.algebraMap_apply R p.ResidueField q.ResidueField
        (algebraMap k R a))
  rw [Ideal.inertiaDeg_eq p, mul_comm]
  exact Module.finrank_mul_finrank k p.ResidueField q.ResidueField

end Negativity
