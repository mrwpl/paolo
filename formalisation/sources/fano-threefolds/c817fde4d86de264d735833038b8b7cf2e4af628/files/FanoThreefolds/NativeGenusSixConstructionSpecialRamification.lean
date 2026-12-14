import FanoThreefolds.NativeGenusSixConstructionSpecialBranchIdeals
import FanoThreefolds.IntrinsicFixedDivisors
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Positivity

open AlgebraicGeometry CategoryTheory Opposite Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelG.RegularCut (cutTwist cutTwistInvertible)

universe u

namespace FanoThreefolds.PanelE.GenusSix.DirectionChart

attribute [local instance] cutTwistInvertible recognitionDivisorInvertible

private theorem nonempty_ample_member_threefold {k : Type u} [Field k] {Z : Scheme.{u}} [IsIntegral Z]
    (s : Z ⟶ Spec (.of k)) [IsProper s] (dim : topologicalKrullDim Z = 3)
    (H : Z.Modules) [hi : Stacks.Ample.IsInvertibleModule Z H] (amp : Scheme.Modules.IsAmple Z H)
    (v : Γ(H,⊤)) (nonzero : v ≠ 0) : Nonempty (zeroScheme Z H v).subscheme := by
  classical
  by_contra empty
  let t := Stacks.SheafOfModules.sectionsOfTop H v
  have ht : t.eval (op ⊤) = v := Stacks.SheafOfModules.sectionsOfTop_eval_top H v
  have noSupport : (zeroScheme Z H (t.eval (op ⊤))).supportSet = ∅ := by
    rw [ht]
    exact Set.eq_empty_iff_forall_notMem.mpr fun x hx => empty ⟨⟨x,hx⟩⟩
  obtain ⟨e⟩ := nonempty_unit_iso_of_supportSet_zeroScheme_eq_empty H t (ht.trans_ne nonzero) noSupport
  have trivial : Z.picardClass H hi = 0 := (Z.picardClass_eq_zero_iff H hi).2 ⟨e.symm⟩
  let P := picardIntersection k s (𝟙 Z) 3 dim.le
  have val := picardIntersection_picardClass k s (𝟙 Z) 3 dim.le (fun _ => H)
  have pos := intersectionNumber_pos k s (𝟙 Z) 3 dim (fun _ => H) (fun _ => amp)
  change P (fun _ => Z.picardClass H hi) = _ at val
  rw [trivial] at val
  have zero : P (fun _ => 0) = 0 := P.map_coord_zero (i := (0 : Fin 3)) rfl
  omega

variable {k : Type u} [Field k] [CharZero k] {ι : Type*}
    (G : ι → polyGrading k 6 2) (F : polyGrading k 7 2) (hc : Square.vertexScalar F ≠ 0)

include hc

/-- The odd homogeneous coordinate does not vanish identically on any nonempty
quadratic sheet, since the two local basis sections are independent. -/
theorem translatedVertexSection_ne_zero [Nonempty (closedQuadrics (fullForms G F)).subscheme] :
    translatedVertexSection G F ≠ 0 := by
  classical
  let π := specialProjection G F hc
  let z := Classical.choice (inferInstance : Nonempty (closedQuadrics (fullForms G F)).subscheme)
  obtain ⟨a, hz⟩ := (specialDirectionCover G F hc).exists_mem z
  have hy : π z ∈ dirChart G a := by
    change z ∈ π ⁻¹ᵁ dirChart G a
    exact (congrArg (fun W => z ∈ W) (specialProjection_preimage G F hc a)).mpr hz
  letI : Nonempty (dirChart G a) := ⟨⟨π z,hy⟩⟩
  letI : Nontrivial (sectionRing G a) := Scheme.component_nontrivial _ _
  let L := smallAmpleHyperplane (sheetIncl G F)
  let U := sheetChart G F a
  let res := L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
  let base := baseChartMap G F hc a
  let eval (r : sectionRing G a × sectionRing G a) :=
    base r.1 • res (smallAmplePivotSection (sheetIncl G F) a.succ) +
      base r.2 • res (translatedVertexSection G F)
  have inj : Function.Injective eval := (basisSections_on_direction G F hc a).1
  intro zero
  have impossible : ((0,1) : sectionRing G a × sectionRing G a) = (0,0) := inj (by simp [eval, zero])
  exact one_ne_zero (congrArg Prod.snd impossible)

/-- The ramification ideal itself is an effective Cartier divisor. Its line is
the restricted projective hyperplane, hence ample; the divisor is nonempty. -/
theorem special_ramification_cartier [IsIntegral (closedQuadrics (fullForms G F)).subscheme]
    (s : (closedQuadrics (fullForms G F)).subscheme ⟶ Spec (.of k)) [IsProper s]
    (d : topologicalKrullDim (closedQuadrics (fullForms G F)).subscheme = 3) :
    let R := ramificationIdeal G F
    ∃ hR : Stacks.Divisors.IsEffectiveCartierDivisor R,
      Nonempty (cutTwist (sheetIncl G F) 1 ≅ Stacks.Divisors.invertibleSheaf R) ∧
      Scheme.Modules.IsAmple _ (Stacks.Divisors.invertibleSheaf R) ∧ Nonempty R.subscheme := by
  intro R
  let Z := (closedQuadrics (fullForms G F)).subscheme
  let H := cutTwist (sheetIncl G F) 1
  let v := translatedVertexSection G F
  have nz : v ≠ 0 := translatedVertexSection_ne_zero G F hc
  let t := Stacks.SheafOfModules.sectionsOfTop H v
  have ht : t.eval (op ⊤) = v := Stacks.SheafOfModules.sectionsOfTop_eval_top H v
  have eqR : R = zeroScheme Z H v := ramificationIdeal_eq_zeroScheme G F
  have cart : Stacks.Divisors.IsEffectiveCartierDivisor R :=
    (congrArg Stacks.Divisors.IsEffectiveCartierDivisor eqR).mpr
      (isEffectiveCartierDivisor_zeroScheme_of_ne_zero H v nz)
  let line : H ≅ Stacks.Divisors.invertibleSheaf R :=
    invertibleSheafIsoZeroSchemeOfIsRegularSection H t (isRegularSection_of_eval_top_ne_zero H t (ht.trans_ne nz)) ≪≫
      eqToIso (congrArg Stacks.Divisors.invertibleSheaf ((congrArg (zeroScheme Z H) ht).trans eqR.symm))
  have amp : Scheme.Modules.IsAmple Z H := smallAmpleHyperplane_ample (sheetIncl G F)
  refine ⟨cart, ⟨line⟩, Scheme.Modules.isAmple_of_iso line amp, ?_⟩
  exact (congrArg (fun I : Z.IdealSheafData => Nonempty I.subscheme) eqR).mpr
    (nonempty_ample_member_threefold s d H amp v nz)

end FanoThreefolds.PanelE.GenusSix.DirectionChart
