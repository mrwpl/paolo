import FanoThreefolds.NativeGenusNineConstructionTwistFrames
import FanoThreefolds.NativeGenusNineConstructionBoundaryPicard

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial Stacks.ProjectiveChart
open Stacks.SheafOfModules
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame (frameScale frameValue)
open FanoThreefolds.PanelE.API20261208.GenusEight (twistHom_apply)
open FanoThreefolds.PanelB (resRing exponent_zero_of_power_lifts_to_unit)
universe u
namespace FanoThreefolds.PanelE.GenusNine.Adjacent
open Transversal LinearAmbient

variable {k : Type u} [Field k]

private theorem scalar_of_bases {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    (v w : M) (bv : Function.Surjective (fun a : S => a • v))
    (bw : Function.Bijective (fun a : S => a • w)) : ∃ a : Sˣ, v = (a : S) • w := by
  obtain ⟨r,hr⟩ := bw.surjective v
  obtain ⟨d,hd⟩ := bv w
  change r • w = v at hr
  change d • v = w at hd
  have dr : d*r=1 := bw.injective (show (d*r) • w = 1 • w by rw [mul_smul,hr,hd,one_smul])
  let h := isUnit_iff_exists_inv'.mpr ⟨d,dr⟩
  exact ⟨h.unit, by rw [h.unit_spec,hr]⟩

private theorem image_of_frame (d : ℤ) (e : omega k ≅ pulledTwist (embedding k) d) (b : Bool) :
    ∃ c : kˣ, e.hom.app (openChart k (mask b)) (frame k (mask b)) =
      constants k (openChart k (mask b)) c.val • frameValue (pulledTwist (embedding k) d)
        (openChart k (mask b)) (twistBasis (embedding k) d (chartIndex (mask b))) := by
  let U := openChart k (mask b)
  let T := pulledTwist (embedding k) d
  let φ := ((_root_.SheafOfModules.evaluation (lagrangianIdeal k).subscheme.ringCatSheaf (op U)).mapIso e).toLinearEquiv
  let v := frame k (mask b)
  let image : Γ(T,U) := φ v
  let w : Γ(T,U) := frameValue T U (twistBasis (embedding k) d (chartIndex (mask b)))
  have spans : Function.Surjective fun a : Γ((lagrangianIdeal k).subscheme,U) => a • image := by
    intro t
    obtain ⟨a,ha⟩ := (frame_basis k (mask b)).surjective (φ.symm t)
    exact ⟨a, (φ.map_smul a v).symm.trans ((congrArg φ ha).trans (φ.apply_symm_apply t))⟩
  obtain ⟨a, eqn⟩ := scalar_of_bases (S := Γ((lagrangianIdeal k).subscheme,U)) (M := Γ(T,U)) image w spans
    (frameScale T U (twistBasis (embedding k) d (chartIndex (mask b))))
  obtain ⟨c,hc⟩ := chart_unit k (mask b) (a : _) a.isUnit
  exact ⟨c, eqn.trans (congrArg (fun r : Γ((lagrangianIdeal k).subscheme,U) => r • w) hc.symm)⟩

private theorem exponent_quotient {A B : Type*} [Group A] [CommGroup B] (β : A →* B)
    (z : B) (d : ℤ) (n : ℕ) (x y : A) (h : β y = z^n * β x * z^d) :
    z^(d+(n:ℤ)) = β (y/x) := by
  rw [map_div,eq_div_iff_mul_eq',zpow_add,h,zpow_natCast]
  ac_rfl

theorem canonical_exponent [CharZero k] (d : ℤ) (e : omega k ≅ pulledTwist (embedding k) d) :
    d = -4 := by
  let G := (lagrangianIdeal k).subscheme
  let i := embedding k
  let T := pulledTwist i d
  let W := overlap k
  let z := ratioUnit i 0 1
  let β := Units.map (constants k W).toMonoidHom
  let v := generatorRestrict T (show W ≤ openChart k (mask true) from inf_le_right) (twistBasis i d 1)
  let y := generatorRestrict T (show W ≤ openChart k (mask false) from inf_le_left) (twistBasis i d 0)
  have zh : z.val = zRatio k := ratioUnit_val i 0 1
  have mult (b : Bool) (inc : W ≤ openChart k (mask b)) :
      ∃ c : kˣ, e.hom.app W ((omega k).val.map (homOfLE inc).op (frame k (mask b))) =
        (β c).val • frameValue T W (generatorRestrict T inc (twistBasis i d (chartIndex (mask b)))) := by
    obtain ⟨c,h⟩ := image_of_frame d e b
    let U := openChart k (mask b)
    let w := frameValue T U (twistBasis i d (chartIndex (mask b)))
    let w' := frameValue T W (generatorRestrict T inc (twistBasis i d (chartIndex (mask b))))
    have nat : e.hom.app W ((omega k).val.map (homOfLE inc).op (frame k (mask b))) =
        T.presheaf.map (homOfLE inc).op (e.hom.app U (frame k (mask b))) :=
      PresheafOfModules.naturality_apply e.hom.val (homOfLE inc).op _
    have lin : T.presheaf.map (homOfLE inc).op (constants k U c.val • w) =
        (show Γ(G,W) from resRing inc (constants k U c.val)) • w' :=
      Scheme.Modules.map_smul T (homOfLE inc) (constants k U c.val) w
    exact ⟨c,nat.trans ((congrArg (T.presheaf.map (homOfLE inc).op) h).trans
      (lin.trans (congrArg (fun a : Γ(G,W) => a • w') (constants_res k inc c.val))))⟩
  obtain ⟨c0,h0⟩ := mult false inf_le_left
  obtain ⟨c1,h1⟩ := mult true inf_le_right
  have tr : frameValue T W y = (z^d).val • frameValue T W v := twist_transition i 0 1 d
  let r0 := (omega k).val.map (homOfLE (show W ≤ openChart k (mask false) from inf_le_left)).op (frame k (mask false))
  have eqU : β c1 = z^(4:ℕ) * β c0 * z^d := by
    apply Units.ext
    apply (frameScale T W v).injective
    have calcScalar : (β c1).val • frameValue T W v = (zRatio k)^4 •
        ((β c0).val • ((z^d).val • frameValue T W v)) :=
      h1.symm.trans ((congrArg (e.hom.app W) (volume_transition k)).trans
        ((Scheme.Modules.Hom.app_smul e.hom _ _).trans
          (congrArg ((zRatio k)^4 • ·) (h0.trans (congrArg ((β c0).val • ·) tr)))))
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, zh, mul_smul] using calcScalar
  let β₁ := Units.map (constants k (openChart k (mask true))).toMonoidHom
  have divEq : z^(d+4) = β (c1/c0) := exponent_quotient β z d 4 c0 c1 eqU
  have lifts : z^(d+4) = Units.map (right k).toMonoidHom (β₁ (c1/c0)) :=
    divEq.trans (Units.ext (constants_res k inf_le_right (c1/c0).val).symm)
  let x := -(localCoordinates k (mask true) 0)
  have hx : right k x = z.val := by
    have h := congrFun (coordinate_change k) 0
    change right k (localCoordinates k (mask true) 0) = -zRatio k at h
    rw [show right k x = -(right k (localCoordinates k (mask true) 0)) from map_neg _ _, h, neg_neg, zh]
  have nonunit : ¬ IsUnit x := by
    intro u
    have v := (u.map (cellRing k (mask true)).toMonoidHom).map (MvPolynomial.eval (0 : Fin 6 → k))
    simpa [x, localCoordinates] using v
  letI : IsIntegral G := ambient_integral k
  obtain ⟨p,hp⟩ := common_point k
  letI : Nonempty W := ⟨⟨p,hp (mask false),hp (mask true)⟩⟩
  have h := exponent_zero_of_power_lifts_to_unit (right k) (map_injective_of_isIntegral G (homOfLE inf_le_right))
    x nonunit z hx (d+4) _ lifts
  omega

/-- The exponent is determined by actual transition functions of the sixth
exterior power. This is an isomorphism of sheaves on the original scheme. -/
theorem ambient_canonical [CharZero k] : Nonempty (omega k ≅ sectionTwist (embedding k) (-4)) := by
  let G := (lagrangianIdeal k).subscheme
  let i := embedding k
  let b := i ≫ inclusion k
  letI := ambient_smooth_dimension k
  let hw : IsInvertible G.presheaf G.ringCatIsSheaf (omega k) :=
    (isInvertible_iff_algebraicGeometry _ _ _).2 (Stacks.Discriminant.isInvertible_relativeDifferentialForms (base k) 6)
  obtain ⟨a,ha⟩ := ambient_twist_surjective k (G.picardClass (omega k) hw)
  obtain ⟨eqn⟩ := (G.picardClass_eq_iff _ _ hw _).1 ((twistHom_apply b a).symm.trans ha).symm
  let f := eqn ≪≫ twistIsoOnSource i a
  obtain rfl := canonical_exponent a f
  exact ⟨f⟩

end FanoThreefolds.PanelE.GenusNine.Adjacent
