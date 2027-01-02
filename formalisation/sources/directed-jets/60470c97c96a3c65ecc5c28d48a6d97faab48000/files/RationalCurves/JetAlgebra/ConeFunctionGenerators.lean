import RationalCurves.JetAlgebra.ClosedTotalSpaceGenerators
import RationalCurves.JetAlgebra.ConeCoefficientSections
import RationalCurves.JetAlgebra.BasedJetGenerators

/-! Algebra generation by the actual chosen-cone coordinate functions,
before and after the actual curve base change. The original cone is a
closed subscheme of the total space; the curve comparison is the actual
affine sections pushout. No total-space base-change isomorphism is assumed. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)

def fullConeFrameFunctions (U : X.toScheme.affineOpens) {a : Γ(fullConeLine X,U.1)}
    (ha : IsFrame (fullConeLine X) U.1 a) (j : Fin ((fullJetData X).N+1)) :
    Γ((Cone.Z (fullJetData X).equations).left, (Cone.Z (fullJetData X).equations).hom ⁻¹ᵁ U.1) :=
  (fullConeCoordinateFunction X j).app U.1 ha.dualSec

theorem fullConeFrameFunctions_adjoin (U : X.toScheme.affineOpens) {a : Γ(fullConeLine X,U.1)}
    (ha : IsFrame (fullConeLine X) U.1 a) :
    letI : Algebra Γ(X.toScheme,U.1)
        Γ((Cone.Z (fullJetData X).equations).left, (Cone.Z (fullJetData X).equations).hom ⁻¹ᵁ U.1) :=
      ((Cone.Z (fullJetData X).equations).hom.appLE U.1
        ((Cone.Z (fullJetData X).equations).hom ⁻¹ᵁ U.1) le_rfl).hom.toAlgebra
    Algebra.adjoin Γ(X.toScheme,U.1) (Set.range (fullConeFrameFunctions X U ha)) = ⊤ := by
  letI : Algebra Γ(X.toScheme,U.1)
      Γ((Cone.Z (fullJetData X).equations).left, (Cone.Z (fullJetData X).equations).hom ⁻¹ᵁ U.1) :=
    ((Cone.Z (fullJetData X).equations).hom.appLE U.1
      ((Cone.Z (fullJetData X).equations).hom ⁻¹ᵁ U.1) le_rfl).hom.toAlgebra
  let T := Algebra.adjoin Γ(X.toScheme,U.1) (Set.range (fullConeFrameFunctions X U ha))
  change T = ⊤
  apply top_unique
  intro x _
  refine closed_totalSpace_sections_induction (fullConeLine X) ((fullJetData X).N+1)
    (Cone.inclusion (fullJetData X).equations) U ha (fun b => b ∈ T) ?_ ?_ ?_ ?_ x
  · intro r
    exact T.algebraMap_mem r
  · intro j
    have e := fullConeCoordinateFunction_section X j U.1 ha.dualSec
    change (fullConeFrameFunctions X U ha j :
      Γ((Cone.Z (fullJetData X).equations).left, (Cone.Z (fullJetData X).equations).hom ⁻¹ᵁ U.1)) = _ at e
    erw [← e]
    exact Algebra.subset_adjoin ⟨j,rfl⟩
  · intro b c hb hc
    exact T.add_mem hb hc
  · intro b c hb hc
    exact T.mul_mem hb hc

end
end RationalCurves.JetAlgebra
