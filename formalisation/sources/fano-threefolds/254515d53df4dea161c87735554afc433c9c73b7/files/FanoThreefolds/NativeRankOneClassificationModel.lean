import FanoThreefolds.NativeFamilyCertificatesModel
import FanoThreefolds.APIDeformationRelationProof

open FanoThreefolds.PanelF.API20261208
open FanoThreefolds.PanelF.Claude20261208

universe u
namespace FanoThreefolds.PanelF.RankOneClassification

/-- The objects carry their original structure maps and the intrinsic
Fano and numerical Picard rank conditions. -/
abbrev RankOneFano (k : Type u) [Field k] :=
  {X : SchemeOverField k // FamilyCertificates.Intrinsic X}

/-- Restrict the existing geometric equivalence to the two endpoints.
Intermediate schemes of a chain retain exactly the original definition. -/
def geometricSetoid (k : Type u) [Field k] : Setoid (RankOneFano k) :=
  Setoid.comap (fun X : RankOneFano k => X.val)
    ⟨DeformationEquivalent, deformation_equivalence (k := k)⟩

abbrev Classes (k : Type u) [Field k] := Quotient (geometricSetoid k)

def classOf {k : Type u} [Field k] (X : RankOneFano k) : Classes k :=
  Quotient.mk (geometricSetoid k) X

/-- Exact integral index and degree with respect to the primitive polarization. -/
abbrev Key := {a : ℤ × ℤ // a ∈ rankOneKeys}

end FanoThreefolds.PanelF.RankOneClassification
