import FanoThreefolds.NativeGenusSixConstructionCoverSectionMaps
import FanoThreefolds.NativeGenusSixConstructionChartBiproduct
import FanoThreefolds.NativeGenusSixConstructionSpecialOddSection
import FanoThreefolds.NativeGenusSixConstructionSpecialPolarization
import FanoThreefolds.NativeGenusSixConstructionSpecialFinite
import StacksFrontier.AlgebraicGeometry.AffinePushforward.Basic
import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Basic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u

namespace FanoThreefolds.PanelE.GenusSix.DirectionChart

variable {k : Type u} [Field k] [CharZero k] {ι : Type*}
variable (G : ι → polyGrading k 6 2) (F : polyGrading k 7 2) (hc : Square.vertexScalar F ≠ 0)

private theorem chart_sum_bijective
    (e : (Scheme.Modules.pullback (specialProjection G F hc)).obj
      (smallAmpleHyperplane (dirIncl G)) ≅ smallAmpleHyperplane (sheetIncl G F))
    (he : ∀ a : Fin 7, e.hom.app ⊤ (pullbackGlobalSections (specialProjection G F hc)
      (smallAmpleHyperplane (dirIncl G)) (smallAmplePivotSection (dirIncl G) a)) =
        smallAmplePivotSection (sheetIncl G F) a.succ) (a : Fin 7) :
    let π := specialProjection G F hc
    let H := smallAmpleHyperplane (dirIncl G)
    let M := smallAmpleHyperplane (sheetIncl G F)
    let V := dirChart G a
    let O : (closedQuadrics G).subscheme.Modules :=
      _root_.SheafOfModules.unit (closedQuadrics G).subscheme.ringCatSheaf
    Function.Bijective (fun p : Γ(H,V) × Γ(O,V) =>
      (evenSectionMap π H M e).app V p.1 + (oddSectionMap π M (translatedVertexSection G F)).app V p.2) := by
  let π := specialProjection G F hc
  let H := smallAmpleHyperplane (dirIncl G)
  let M := smallAmpleHyperplane (sheetIncl G F)
  let V := dirChart G a
  let U := sheetChart G F a
  let pre := specialProjection_preimage G F hc a
  let res : Γ(M,π ⁻¹ᵁ V) →+ Γ(M,U) := (M.presheaf.map (homOfLE pre.ge).op).hom
  let t := smallAmplePivotSection (sheetIncl G F) a.succ
  let oddSec := translatedVertexSection G F
  let evenCol (x : Γ(H,V)) : Γ(M,π ⁻¹ᵁ V) := (evenSectionMap π H M e).app V x
  let oddCol (y : sectionRing G a) : Γ(M,π ⁻¹ᵁ V) := (oddSectionMap π M oddSec).app V y
  let f (p : Γ(H,V) × sectionRing G a) := evenCol p.1 + oddCol p.2
  let topRes := M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
  let m := baseChartMap G F hc a
  let c := smallAmplePivotFrame (dirIncl G) a V le_rfl
  let v := c.toEquiv.prodCongr (Equiv.refl (sectionRing G a))
  have scale (z : sectionRing G a) (w : Γ(M,⊤)) :
      π.appLE V U pre.ge z • topRes w = m z • topRes w :=
    congrArg (fun x : sectionRing (fullForms G F) a.succ => x • topRes w)
      (ConcreteCategory.congr_hom (specialProjection_appLE G F hc a) z)
  have val (r : sectionRing G a × sectionRing G a) :
      res (f (v r)) = m r.1 • topRes t + m r.2 • topRes oddSec := by
    have left : res (evenCol (c r.1)) = m r.1 • topRes t :=
      ((congrArg (fun x : Γ(H,V) => res (evenCol x))
        (smallAmplePivotFrame_apply (dirIncl G) a V le_rfl r.1)).trans
        (evenSectionMap_on_chart π H M e V U pre.ge r.1
          (smallAmplePivotSection (dirIncl G) a) t (he a))).trans (scale r.1 t)
    have right : res (oddCol r.2) = m r.2 • topRes oddSec :=
      (oddSectionMap_on_chart π M oddSec V U pre.ge r.2).trans (scale r.2 oddSec)
    exact (res.map_add (evenCol (c r.1)) (oddCol r.2)).trans
      (congrArg₂ (fun x y : Γ(M,U) => x + y) left right)
  have h := (congrArg Function.Bijective (funext val)).mpr (basisSections_on_direction G F hc a)
  have inj : Function.Injective res := (restriction_bijective_of_eq M pre).1
  exact bijective_of_chart_coordinates v f res inj h

/-- On the actual special projection, its hyperplane sheaf pushes forward to the
sum of the base hyperplane and the base structure sheaf. This isomorphism also
applies along the branch and when some direction charts are empty. -/
theorem specialProjection_hyperplane_pushforward :
    Nonempty ((Scheme.Modules.pushforward (specialProjection G F hc)).obj
      (smallAmpleHyperplane (sheetIncl G F)) ≅
        smallAmpleHyperplane (dirIncl G) ⊞ _root_.SheafOfModules.unit (closedQuadrics G).subscheme.ringCatSheaf) := by
  let π := specialProjection G F hc
  let H := smallAmpleHyperplane (dirIncl G)
  let M := smallAmpleHyperplane (sheetIncl G F)
  let O : (closedQuadrics G).subscheme.Modules :=
    _root_.SheafOfModules.unit (closedQuadrics G).subscheme.ringCatSheaf
  let P := (Scheme.Modules.pushforward π).obj M
  have finite : IsFinite π := (specialProjection_finite_flat_surjective G F hc).1
  have affine : IsAffineHom π := @IsFinite.toIsAffineHom _ _ π finite
  have qH : H.IsQuasicoherent := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule H
  have qM : M.IsQuasicoherent := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule M
  have qO : O.IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit (closedQuadrics G).subscheme
  have qP : P.IsQuasicoherent :=
    @Stacks.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom
      _ _ π M affine qM
  obtain ⟨e, he⟩ := specialProjection_polarized G F hc
  let s : H ⟶ P := evenSectionMap π H M e
  let t : O ⟶ P := oddSectionMap π M (translatedVertexSection G F)
  let : IsIso (biprod.desc s t) :=
    @isIso_biprodDesc_affine_cover _ H O P qH qO qP s t (Fin 7) (dirChart G)
      (fun x => (dirChart_cover G).exists_mem x)
      (fun a => isAffineOpen_subschemeChart (dirIncl G) a) (chart_sum_bijective G F hc e he)
  exact ⟨(asIso (biprod.desc s t)).symm⟩

end FanoThreefolds.PanelE.GenusSix.DirectionChart
