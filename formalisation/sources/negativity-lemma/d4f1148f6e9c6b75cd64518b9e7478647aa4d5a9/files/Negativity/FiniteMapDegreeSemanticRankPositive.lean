import Negativity.FiniteMapDegreeSemanticResidueComp

/-! Positivity of the finite-map scaling factor. A nonzero finite
integral algebra over a domain has positive generic rank. -/

noncomputable section

namespace Negativity

theorem finiteDomainAlgebra_finrank_pos
    (R S : Type*) [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [Algebra R S]
    [Module.Finite R S]
    (hinj : Function.Injective (algebraMap R S)) :
    0 < Module.finrank R S := by
  haveI : FaithfulSMul R S :=
    (faithfulSMul_iff_algebraMap_injective R S).2 hinj
  exact Module.finrank_pos

end Negativity
