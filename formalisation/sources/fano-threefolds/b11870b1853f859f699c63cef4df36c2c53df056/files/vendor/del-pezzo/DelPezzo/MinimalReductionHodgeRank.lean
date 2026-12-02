import DelPezzo.MinimalReductionProposal
import StacksFrontier.AlgebraicGeometry.DeRham.HodgeWeil.BaseChangeBijective

open CategoryTheory AlgebraicGeometry
open Stacks.HodgeWeil

universe u

namespace DelPezzo.CastelnuovoSurface

attribute [local instance] HasDerivedCategory.standard

variable {k : Type u} [Field k]

/-- The actual Hodge group H¹(Ω¹) is a finite-dimensional vector space over the
ground field, in the module realization used for pullbacks and first Chern classes. -/
theorem finiteDimensional_hodgeOneOne (A : CastelnuovoSurface k) :
    FiniteDimensional k (SheafOfModules.hodgeCohomologyComponent (formsAlgebras A.s) 1 1) := by
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  let hproj := (AlgebraicGeometry.isProjectiveVariety_iff_isProjective k A.s).1 A.surface.1
  let T := Stacks.WeilCohomology.SmoothProjectiveScheme.mk A.s A.surface.2.1 hproj
  letI : IsProper T.obj.hom := hproj.isProper
  have := finiteDimensional_pointCohomology_derivedFormsDirectImage T.obj.hom 1 1
  exact (hodgeLerayEquiv T 1 1).finiteDimensional

end DelPezzo.CastelnuovoSurface
