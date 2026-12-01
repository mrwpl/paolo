import Negativity.FiniteMapDegreeSemanticGeometricFiber
import Mathlib.LinearAlgebra.Dimension.Localization

/-! The finite affine scaling factor is the genuine degree of the
induced extension of fraction fields. No separability assumption is used. -/

noncomputable section

namespace Negativity

theorem finiteDomainAlgebra_finrank_eq_genericFieldDegree
    (R S : Type*) [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [Algebra R S]
    (hinj : Function.Injective (algebraMap R S)) :
    letI : Algebra (FractionRing R) (FractionRing S) := by
      haveI : FaithfulSMul R (FractionRing S) :=
        (faithfulSMul_iff_algebraMap_injective R (FractionRing S)).2
          (by
            rw [IsScalarTower.algebraMap_eq R S (FractionRing S)]
            exact (IsFractionRing.injective S (FractionRing S)).comp hinj)
      exact FractionRing.liftAlgebra R (FractionRing S)
    Module.finrank (FractionRing R) (FractionRing S) =
      Module.finrank R S := by
  haveI : FaithfulSMul R (FractionRing S) :=
    (faithfulSMul_iff_algebraMap_injective R (FractionRing S)).2
      (by
        rw [IsScalarTower.algebraMap_eq R S (FractionRing S)]
        exact (IsFractionRing.injective S (FractionRing S)).comp hinj)
  letI : Algebra (FractionRing R) (FractionRing S) :=
    FractionRing.liftAlgebra R (FractionRing S)
  letI : IsScalarTower R (FractionRing R) (FractionRing S) :=
    FractionRing.isScalarTower_liftAlgebra R (FractionRing S)
  letI : IsScalarTower R S (FractionRing S) := inferInstance
  exact IsFractionRing.finrank_eq R (FractionRing R) S (FractionRing S)

end Negativity
