import FanoThreefolds.PanelEPointCanonicalPresentation
import FanoThreefolds.PanelEResidualSmallAmpleHyperplane
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HyperplaneTwistSequence

open AlgebraicGeometry CategoryTheory Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.AlgebraicGeometry.HyperplaneTwistSequence (pullbackTensorPowModuleIntIso tensorPowModuleIsoOfIsoInt)
open Stacks.Ample (tensorPowModule)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

noncomputable section
namespace FanoThreefolds.PanelE
universe u
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- Transport the actual polarization used for the original embedding to its
equation presentation, keeping both maps to the same projective space. -/
def pointBase_power_on_equation_presentation {k : Type u} [Field k] {X Y : Scheme.{u}}
    {n : ℕ} (s : X ⟶ Spec (.of k)) (t : Y ⟶ Spec (.of k))
    (j : X ⟶ Proj (polyGrading k n)) (l : Y ⟶ Proj (polyGrading k n))
    (e : X ≅ Y) (base : e.hom ≫ t = s) (ambient : e.hom ≫ l = j)
    [Stacks.Ample.IsInvertibleModule X (canonicalBundle s)]
    [Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s))]
    [Stacks.Ample.IsInvertibleModule Y (sheafDual (canonicalBundle t))]
    (r : ℤ) (power : tensorPowModule X (sheafDual (canonicalBundle s)) r ≅ smallAmpleHyperplane j) :
    tensorPowModule Y (sheafDual (canonicalBundle t)) r ≅ smallAmpleHyperplane l := by
  let A := sheafDual (canonicalBundle s)
  let B := sheafDual (canonicalBundle t)
  let P : Scheme.{u} := Proj (polyGrading k n)
  let O : P.Modules := twistingSheaf (polyGrading k n) 1
  letI : Stacks.Ample.IsInvertibleModule Y ((Scheme.Modules.pullback e.inv).obj A) :=
    isInvertible_pullbackObj e.inv A
  have back : e.inv ≫ s = t := by rw [← base,e.inv_hom_id_assoc]
  have hyper : e.inv ≫ j = l := by rw [← ambient,e.inv_hom_id_assoc]
  let can := pointBase_anticanonicalIso t s e.symm back
  exact (tensorPowModuleIsoOfIsoInt Y _ B can r).symm ≪≫ (pullbackTensorPowModuleIntIso e.inv A r).symm ≪≫
    (Scheme.Modules.pullback e.inv).mapIso power ≪≫ (Scheme.Modules.pullbackComp e.inv j).app O ≪≫
    (Scheme.Modules.pullbackCongr hyper).app O

end FanoThreefolds.PanelE
