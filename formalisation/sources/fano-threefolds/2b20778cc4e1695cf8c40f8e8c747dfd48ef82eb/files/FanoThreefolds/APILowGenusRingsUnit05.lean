import FanoThreefolds.APILowGenusRingsUnit03
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
import StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.ChartMembership

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelG.RegularCut
open FanoThreefolds.PanelB (regularParameterSections)

universe u
namespace FanoThreefolds.PanelE.API20261207
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible cutBaseInvertible cutTwistInvertible

/-- Faithfully flat pullback detects ideal inclusions, also on the ramification divisor. -/
theorem ideal_le_of_cover_le {X Y : Scheme.{u}} (π : X ⟶ Y) [Flat π]
    (onto : Function.Surjective π) (I J : Y.IdealSheafData) (le : I.comap π ≤ J.comap π) : I ≤ J := by
  apply IdealSheafData.le_of_stalk_le
  intro p
  obtain ⟨x,rfl⟩ := onto p
  let R := Y.presheaf.stalk (π x)
  let S := X.presheaf.stalk x
  letI : Algebra R S := (π.stalkMap x).hom.toAlgebra
  letI : IsLocalHom (algebraMap R S) := inferInstanceAs (IsLocalHom (π.stalkMap x).hom)
  letI : Module.Flat R S := Flat.stalkMap π x
  letI : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have st := IdealSheafData.stalk_mono le x
  rw [idealStalk_comap_eq_map,idealStalk_comap_eq_map] at st
  change (IdealSheafData.stalk I (π x)).map (algebraMap R S) ≤
    (IdealSheafData.stalk J (π x)).map (algebraMap R S) at st
  have contracted := Ideal.comap_mono (f := algebraMap R S) st
  simpa only [Ideal.comap_map_eq_self_of_faithfullyFlat] using contracted

/-- A form divisible on a flat cover by a nonzero base section already admits
an ambient polynomial quotient on the complete-intersection base. -/
theorem cover_form_division {k : Type u} [Field k] {N m w : ℕ} {X Y : Scheme.{u}} [IsIntegral Y]
    (π : X ⟶ Y) [Flat π] (onto : Function.Surjective π)
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k N)) {ls : List (Form k N)}
    (tower : CutTower k N i ls) (room : ls.length < N)
    (a : polyGrading k N (w+m)) (b : polyGrading k N m) (nz : LowGenus.restrictForms i m b ≠ 0)
    (div : (equationIdeal a).comap (π ≫ i) ≤ (equationIdeal b).comap (π ≫ i)) :
    ∃ c : polyGrading k N w, LowGenus.restrictForms i (w+m) a = LowGenus.restrictForms i (w+m)
      ⟨c.val*b.val,SetLike.mul_mem_graded c.property b.property⟩ := by
  let f : Form k N := ⟨m,b⟩
  let l := (cutIdeal i f).subschemeι
  letI : IsClosedImmersion i := tower.closedImmersion
  have le : (equationIdeal a).comap i ≤ cutIdeal i f := by
    rw [cutIdeal_eq_comap]
    exact ideal_le_of_cover_le π onto _ _ (by simpa only [← Scheme.IdealSheafData.comap_comp] using div)
  have vanish : LowGenus.restrictForms (l ≫ i) (w+m) a = 0 := by
    apply (LowGenus.equationIdeal_le_iff _ a).mp
    rw [Scheme.Hom.ker_comp]
    apply Scheme.IdealSheafData.le_map_iff_comap_le.mpr
    exact le.trans (cutIdeal i f).ker_subschemeι.ge
  have reg := isRegularSection_of_eval_top_ne_zero (X := Y) (cutTwist i m) (cutSection i f)
    ((cutSection_eval i f).trans_ne nz)
  obtain ⟨v,hv⟩ := ((regularParameterSections (i ≫ projToSpecCoeff k N) (cutTwist i m) _ _
    (cutSection i f) reg (formProductIso i w m)).2.1 _).mp ((forms_comp_zero l i _ a).1 vanish)
  obtain ⟨c,rfl⟩ := cutTower_forms_onto tower room w v
  exact ⟨c,hv.symm.trans (form_action i f w c)⟩

end FanoThreefolds.PanelE.API20261207
