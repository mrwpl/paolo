import RationalCurves.UntwistProduct

/-! Untwisting the family of sections gives the injection from the
inverse twist to the direct sum of the coordinate lines. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open CategoryTheory.MonoidalCategory CategoryTheory.Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3600

namespace Arrows
variable {Z : Scheme.{u}}

variable (T : Z.Modules) [T.IsLineBundle] {ι : Type} [Fintype ι]
    (N : ι → Z.Modules) [∀ i, (N i).IsLineBundle]
    (s : ∀ i, Γ(moduleTensor T (N i),⊤))

def bundle : dual T ⟶ ⨁ N :=
  biproduct.lift (fun i => coordinate T (N i) (s i))

theorem bundle_proj (i : ι) :
    bundle T N s ≫ biproduct.π N i = coordinate T (N i) (s i) := by
  unfold bundle
  rw [biproduct.lift_π]

theorem injects (h : ∀ z : Z, ∃ i, ¬ IsZeroAt (s i) z) :
    Mono (bundle T N s) := by
  have := equiv T
  constructor
  intro A f g e
  apply (tensorLeft T).map_injective
  apply (cancel_mono (pair T).hom).mp
  apply jointly s h
  intro i
  apply (cancel_mono (tensorIsoTensorObj T (N i)).hom).mp
  have c := congrArg (fun l => l ≫ biproduct.π N i) e
  change (f ≫ bundle T N s) ≫ _ = (g ≫ bundle T N s) ≫ _ at c
  rw [Category.assoc,Category.assoc,bundle_proj] at c
  have t := congrArg (tensorLeft T).map c
  rw [Functor.map_comp,Functor.map_comp,coordinate_spec] at t
  simpa only [Category.assoc] using t

end Arrows
end
end RationalCurves.Ambient
