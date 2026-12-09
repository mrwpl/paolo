import FanoThreefolds.APIGenusThreeDeformationUnit02
import FanoThreefolds.APILowGenusRingsUnit09

open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open MvPolynomial
universe u
namespace FanoThreefolds.PanelE.API20261208
open API20261207
noncomputable section

/-- Equations in the five original coordinates and the weight-two cover coordinate. -/
def coverPair {k : Type u} [Field k] (Q : polyGrading k 4 2) (G : polyGrading k 4 4) : WeightedPair k where
  quadric := ⟨rename Fin.castSucc Q.val, by
    intro d hd
    simpa only [Finsupp.weight_eq_sum, nsmul_eq_mul, Nat.cast_id, coverWeights] using
      (base_weight 2 Q.val Q.2 d (MvPolynomial.mem_support_iff.mpr hd))⟩
  quartic := ⟨coverEquation G.val, by
    intro d hd
    simpa only [Finsupp.weight_eq_sum, nsmul_eq_mul, Nat.cast_id, coverWeights] using
      (coverEquation_weight 2 G.val G.2 d (MvPolynomial.mem_support_iff.mpr hd))⟩

end
end FanoThreefolds.PanelE.API20261208
