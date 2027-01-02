import RationalCurves.BlockPrimeTest
import MiyaokaMori.AlgebraicGeometry.Proj.ProjectiveSpace.ProjectivizationOverRing

/-! A family with no common zero separates functions, on every open.
No assumption of reducedness of the base is needed. -/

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

variable {ι : Type} {M : ι → Z.Modules} [∀ i, (M i).IsLineBundle]
  (s : ∀ i, Γ(M i,⊤)) (h : ∀ z : Z, ∃ i, ¬ IsZeroAt (s i) z)

include h in
theorem separates (U : Z.Opens) (a b : Γ(Z,U))
    (e : ∀ i, a • (M i).res (le_top : U ≤ ⊤) (s i) = b • (M i).res (le_top : U ≤ ⊤) (s i)) :
    a = b := by
  choose i hi using h
  let W : U → Z.Opens := fun z => U ⊓ (M (i z)).nonvanishingLocus (s (i z))
  have hc : U ≤ iSup W := by
    intro z hz
    exact Opens.mem_iSup.mpr ⟨⟨z,hz⟩,hz,hi z⟩
  let B : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
  let Q : TopCat.Sheaf Ab Z := ⟨_,B.isSheaf⟩
  refine Q.eq_of_locally_eq' W U (fun _ => homOfLE inf_le_left) hc a b (fun z => ?_)
  have f := isFrame_res_nonvanishingLocus (M (i z)) (s (i z))
  apply (f (W z) inf_le_right).injective
  have ee := congrArg ((M (i z)).res (inf_le_left : W z ≤ U)) (e (i z))
  rw [res_smul,res_smul,res_res] at ee
  change _ • (M (i z)).res _ ((M (i z)).res _ _) = _ • (M (i z)).res _ ((M (i z)).res _ _)
  rw [res_res]
  exact ee

include h in
theorem jointly {A : Z.Modules} (f g : A ⟶ 𝟙_ Z.Modules)
    (e : ∀ i, f ≫ homOfSection _ (s i) = g ≫ homOfSection _ (s i)) : f = g := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  refine separates s h U (f.app U x) (g.app U x) (fun i => ?_)
  have ht (r : Γ(Z,U)) : Scheme.Modules.Hom.app (M := 𝟙_ Z.Modules) (homOfSection (M i) (s i)) U r =
      r • (M i).res (le_top : U ≤ ⊤) (s i) := homOfSection_app _ _ _ _
  rw [← ht,← ht]
  exact congrArg (fun l : A ⟶ M i => l.app U x) (e i)

end Arrows
end
end RationalCurves.Ambient
