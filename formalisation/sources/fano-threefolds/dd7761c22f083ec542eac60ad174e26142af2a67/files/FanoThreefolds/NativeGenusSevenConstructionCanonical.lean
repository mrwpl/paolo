import FanoThreefolds.NativeGenusSevenConstructionPicard
import FanoThreefolds.NativeGenusSevenConstructionVolumeFrame
import FanoThreefolds.NativeGenusNineConstructionTwistFrames

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial Stacks.ProjectiveChart
open Stacks.SheafOfModules
open FanoThreefolds.PanelG.RegularCut (cutTwist)
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame (frameScale frameValue)
open FanoThreefolds.PanelE.GenusNine.Adjacent (ratioUnit ratioUnit_val twistBasis twist_transition)
open FanoThreefolds.PanelB (resRing exponent_zero_of_power_lifts_to_unit)
universe u
namespace FanoThreefolds.PanelE.GenusSeven.Adjacent
open Spinor
noncomputable section
variable {k : Type u} [Field k]

private theorem associate_generators {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (x y : M) (sx : Function.Surjective (fun a : A => a • x))
    (sy : Function.Bijective (fun a : A => a • y)) : ∃ a : Aˣ, x = (a : A) • y := by
  obtain ⟨a,ha⟩ := sy.2 x
  obtain ⟨b,hb⟩ := sx y
  change a • y = x at ha
  change b • x = y at hb
  have inv : b*a=1 := sy.1 (show (b*a) • y = (1:A) • y by rw [mul_smul,ha,hb,one_smul])
  let h := isUnit_iff_exists_inv'.mpr ⟨b,inv⟩
  exact ⟨h.unit,by rw [h.unit_spec,ha]⟩

private theorem chart_basis_image {M : (ambient k).Modules} (b : Bool)
    (v : Γ(M,U k b)) (bv : Function.Surjective (fun r : Γ(ambient k,U k b) => r • v))
    (d : ℤ) (e : M ≅ cutTwist (embedding k) d) :
    ∃ c : kˣ, e.hom.app (U k b) v = constants k (U k b) c.val •
      frameValue (cutTwist (embedding k) d) (U k b) (twistBasis (embedding k) d (j0 b)) := by
  let U' := U k b
  let T := cutTwist (embedding k) d
  let φ := ((_root_.SheafOfModules.evaluation (ambient k).ringCatSheaf (op U')).mapIso e).toLinearEquiv
  let v' : Γ(T,U') := φ v
  let w : Γ(T,U') := frameValue T U' (twistBasis (embedding k) d (j0 b))
  have spans : Function.Surjective (fun r : Γ(ambient k,U') => r • v') := by
    intro y
    obtain ⟨r,hr⟩ := bv (φ.symm y)
    exact ⟨r,(φ.map_smul r v).symm.trans ((congrArg φ hr).trans (φ.apply_symm_apply y))⟩
  obtain ⟨a,ha⟩ := associate_generators (A := Γ(ambient k,U')) (M := Γ(T,U')) v' w spans
    (frameScale T U' (twistBasis (embedding k) d (j0 b)))
  obtain ⟨c,hc⟩ := chart_unit k b a.val a.isUnit
  exact ⟨c,ha.trans (congrArg (fun r : Γ(ambient k,U') => r • w) hc.symm)⟩

private theorem chart_quotient {A B : Type*} [Group A] [CommGroup B] (β : A →* B)
    (z : B) (d : ℤ) (n : ℕ) (x y : A) (h : β y = z^n * β x * z^d) :
    z^(d+(n:ℤ)) = β (y/x) := by
  rw [map_div,eq_div_iff_mul_eq',zpow_add,h,zpow_natCast]
  ac_rfl

private theorem pivot_nonunit :
    ¬ IsUnit (PointProjAtlas.coordRatio (embedding k) 1 0) := by
  intro h
  let e := Spinor.chartRingEquiv k 1
  have mapped : IsUnit (e (schemeCoordinates k 1 0)) := h.map e.toMonoidHom
  have eqn : e (schemeCoordinates k 1 0) = chartVector 1 (MvPolynomial.X (R := k)) 0 :=
    chartRingEquiv_coordinate k 1 0
  exact (prime_scalar_polynomial (k := k) 1 (by decide)).not_unit ((congrArg IsUnit eqn).mp mapped)

/-- Compare an actual invertible sheaf with O(d) by the transition of two bases
on the adjacent affine spinor charts. The exponent follows from the nonunit pivot. -/
theorem exponent_from_bases {M : (ambient k).Modules}
    (v : (b : Bool) → Γ(M,U k b))
    (basis : ∀ b, Function.Bijective (fun a : Γ(ambient k,U k b) => a • v b))
    (n : ℕ) (shift : M.val.map (homOfLE (show W k ≤ U k true from inf_le_right)).op (v true) =
      (inversePivot k)^n • (show Γ(M,W k) from
        M.val.map (homOfLE (show W k ≤ U k false from inf_le_left)).op (v false)))
    (d : ℤ) (e : M ≅ cutTwist (embedding k) d) : d = -(n : ℤ) := by
  let i := embedding k
  let T := cutTwist i d
  let z := ratioUnit i 0 1
  let β := Units.map (constants k (W k)).toMonoidHom
  let stage (b : Bool) := twistBasis i d (j0 b)
  let finer (b : Bool) (h : W k ≤ U k b) := generatorRestrict T h (stage b)
  have hu : z.val = inversePivot k := ratioUnit_val i 0 1
  have coeff (b : Bool) (h : W k ≤ U k b) :
      ∃ c : kˣ, e.hom.app (W k) (M.val.map (homOfLE h).op (v b)) =
        (β c).val • frameValue T (W k) (finer b h) := by
    let U' := U k b
    let w : Γ(T,U') := frameValue T U' (stage b)
    let w' : Γ(T,W k) := frameValue T (W k) (finer b h)
    obtain ⟨c,hc⟩ := chart_basis_image (k := k) (M := M) b (v b) (basis b).surjective d e
    have nat : e.hom.app (W k) (M.val.map (homOfLE h).op (v b)) =
        T.presheaf.map (homOfLE h).op (e.hom.app U' (v b)) :=
      PresheafOfModules.naturality_apply e.hom.val (homOfLE h).op _
    have lin : T.presheaf.map (homOfLE h).op (constants k U' c.val • w) =
        (show Γ(ambient k,W k) from resRing h (constants k U' c.val)) • w' :=
      Scheme.Modules.map_smul T (homOfLE h) (constants k U' c.val) w
    exact ⟨c,nat.trans ((congrArg (T.presheaf.map (homOfLE h).op) hc).trans
      (lin.trans (congrArg (fun r : Γ(ambient k,W k) => r • w') (constants_res k h c.val))))⟩
  obtain ⟨c0,h0⟩ := coeff false inf_le_left
  obtain ⟨c1,h1⟩ := coeff true inf_le_right
  let w := frameValue T (W k) (finer true inf_le_right)
  have tr : frameValue T (W k) (finer false inf_le_left) = (z^d).val • w := twist_transition i 0 1 d
  have eqn : β c1 = z^n * β c0 * z^d := by
    apply Units.ext
    apply (frameScale T (W k) (finer true inf_le_right)).injective
    have eqw : (β c1).val • w = (inversePivot k)^n • ((β c0).val • ((z^d).val • w)) :=
      h1.symm.trans ((congrArg (e.hom.app (W k)) shift).trans
        ((Scheme.Modules.Hom.app_smul e.hom _ _).trans
          (congrArg ((inversePivot k)^n • ·) (h0.trans (congrArg ((β c0).val • ·) tr)))))
    simpa only [Units.val_mul,Units.val_pow_eq_pow_val,hu,mul_smul] using eqw
  have div : z^(d+(n:ℤ)) = β (c1/c0) := chart_quotient β z d n c0 c1 eqn
  let β1 := Units.map (constants k (U k true)).toMonoidHom
  have lifts : z^(d+(n:ℤ)) = Units.map (right k).toMonoidHom (β1 (c1/c0)) :=
    div.trans (Units.ext (constants_res k inf_le_right (c1/c0).val).symm)
  let x := PointProjAtlas.coordRatio i 1 0
  have notUnit : ¬ IsUnit x := pivot_nonunit (k := k)
  letI : IsIntegral (ambient k) := ambient_integral k
  obtain ⟨p,hp⟩ := common_point k
  letI : Nonempty (W k) := ⟨⟨p,hp 0,hp 1⟩⟩
  have zero := exponent_zero_of_power_lifts_to_unit (right k)
    (map_injective_of_isIntegral (ambient k) (homOfLE inf_le_right)) x notUnit z hu.symm
    (d+(n:ℤ)) _ lifts
  omega

/-- The intrinsic top relative forms on the ten-dimensional half-spin variety
are O(-8) for the original polynomial embedding, as actual invertible sheaves. -/
theorem ambient_canonical [IsAlgClosed k] [CharZero k] :
    Nonempty (omega k ≅ cutTwist (embedding k) (-8)) := by
  let S := ambient k
  letI := ambient_smooth_dimension k
  have inv : IsInvertible S.presheaf S.ringCatIsSheaf (omega k) :=
    (isInvertible_iff_algebraicGeometry _ _ _).2
      (Stacks.Discriminant.isInvertible_relativeDifferentialForms (ambientBase k) 10)
  obtain ⟨d,hd⟩ := ambient_twist_surjective k (S.picardClass (omega k) inv)
  obtain ⟨e⟩ := (S.picardClass_eq_iff _ _ inv _).1 ((twistHom_apply (embedding k) d).symm.trans hd).symm
  obtain rfl := exponent_from_bases (frameSection k) (frame_basis k) 8 (volume_transition k) d e
  exact ⟨e⟩

end
end FanoThreefolds.PanelE.GenusSeven.Adjacent
