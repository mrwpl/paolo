import FanoThreefolds.NativeGenusTwelveConstructionReferenceTransition
import FanoThreefolds.NativeGenusNineConstructionTwistFrames

open AlgebraicGeometry CategoryTheory Opposite Stacks.ProjectiveChart
open Stacks.SheafOfModules
open FanoThreefolds.PanelG.RegularCut (cutTwist)
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame (frameScale frameValue)
open FanoThreefolds.PanelE.GenusNine.Adjacent (ratioUnit ratioUnit_val twistBasis twist_transition)
open FanoThreefolds.PanelE.GenusTen.Adjoint (twistHom twistHom_apply)
open FanoThreefolds.PanelB (resRing)
universe u
namespace FanoThreefolds.PanelE.GenusTwelve.Reference
noncomputable section

/-- Two elements which are both primitive for x cannot differ by a nonzero
power of x in an injective localization. -/
theorem exponent_zero {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (inject : Function.Injective f) (x a b : A) (ha : ¬ x ∣ a) (hb : ¬ x ∣ b)
    (z : Bˣ) (hz : f x = z.val) (n : ℤ) (h : f a = (z^n).val * f b) : n = 0 := by
  have no (v w : A) (nv : ¬ x ∣ v) (m : ℤ) (hm : 0 < m)
      (eq : f v = (z^m).val * f w) : False := by
    let r := (m-1).toNat
    have mr : m = ((r+1 : ℕ) : ℤ) := by unfold r; omega
    rw [mr,zpow_natCast,Units.val_pow_eq_pow_val,← hz] at eq
    apply nv
    refine ⟨x^r * w,inject ?_⟩
    rw [eq,map_mul,map_mul,map_pow,pow_succ',mul_assoc]
  rcases lt_trichotomy n 0 with lt | eq | gt
  · have other : f b = (z^(-n)).val * f a := by
      rw [h,← mul_assoc,← Units.val_mul,← zpow_add,neg_add_cancel,zpow_zero,Units.val_one,one_mul]
    exact (no b a hb (-n) (by omega) other).elim
  · exact eq
  · exact (no a b ha n gt h).elim

private theorem generator_unit {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (x y : M) (sx : Function.Surjective (fun a : A => a • x))
    (sy : Function.Bijective (fun a : A => a • y)) : ∃ a : Aˣ, x = (a : A) • y := by
  obtain ⟨a,ha⟩ := sy.2 x
  obtain ⟨b,hb⟩ := sx y
  change a • y = x at ha
  change b • x = y at hb
  have inv : b*a=1 := sy.1 (show (b*a) • y = (1:A) • y by rw [mul_smul,ha,hb,one_smul])
  let h := isUnit_iff_exists_inv'.mpr ⟨b,inv⟩
  exact ⟨h.unit,by rw [h.unit_spec,ha]⟩

variable (k : Type u) [Field k]

private theorem p_image (d : ℤ) (e : omega k ≅ cutTwist (inclusion k) d) :
    ∃ c : kˣ, e.hom.app (U k) (pVolume k) = constants k (U k) c.val •
      frameValue (cutTwist (inclusion k) d) (U k) (twistBasis (inclusion k) d (position p)) := by
  let T := cutTwist (inclusion k) d
  let φ := ((_root_.SheafOfModules.evaluation (member k).ringCatSheaf (op (U k))).mapIso e).toLinearEquiv
  let x : Γ(T,U k) := φ (pVolume k)
  let w : Γ(T,U k) := frameValue T _ (twistBasis (inclusion k) d (position p))
  have spans : Function.Surjective (fun a : Γ(member k,U k) => a • x) := by
    intro y
    obtain ⟨a,ha⟩ := (p_basis k).surjective (φ.symm y)
    exact ⟨a,(φ.map_smul a (pVolume k)).symm.trans ((congrArg φ ha).trans (φ.apply_symm_apply y))⟩
  obtain ⟨a,ha⟩ := generator_unit (A := Γ(member k,U k)) (M := Γ(T,U k)) x w spans
    (frameScale T (U k) (twistBasis (inclusion k) d (position p)))
  obtain ⟨c,hc⟩ := p_unit k a.val a.isUnit
  exact ⟨c,ha.trans (congrArg (fun r : Γ(member k,U k) => r • w) hc.symm)⟩

private theorem q_image (d : ℤ) (e : omega k ≅ cutTwist (inclusion k) d) :
    ∃ a : Γ(member k,V k), (¬ ratio (inclusion k) q p ∣ a) ∧
      e.hom.app (V k) (qVolume k) = a •
        frameValue (cutTwist (inclusion k) d) (V k) (twistBasis (inclusion k) d (position q)) := by
  let T := cutTwist (inclusion k) d
  let φ := ((_root_.SheafOfModules.evaluation (member k).ringCatSheaf (op (V k))).mapIso e).toLinearEquiv
  let w : Γ(T,V k) := frameValue T _ (twistBasis (inclusion k) d (position q))
  obtain ⟨a,ha⟩ := (frameScale T (V k) (twistBasis (inclusion k) d (position q))).surjective
    (φ (qVolume k))
  change a • w = φ (qVolume k) at ha
  refine ⟨a,?_,ha.symm⟩
  rintro ⟨b,hb⟩
  apply q_primitive k (φ.symm (b • w))
  apply φ.injective
  rw [← ha,hb,mul_smul]
  let t : Γ(member k,V k) := ratio (inclusion k) q p
  exact ((φ.map_smul t (φ.symm (b • w))).trans
    (congrArg (fun y : Γ(T,V k) => t • y) (φ.apply_symm_apply (b • w)))).symm

private theorem image_res {G : Scheme.{u}} {A B : G.Opens} (h : B ≤ A)
    {M T : G.Modules} (e : M ≅ T) (v : Γ(M,A)) (r : Γ(G,A))
    (w : GeneratorSections G.toRingedSpace T A)
    (rel : e.hom.app A v = r • frameValue T A w) :
    e.hom.app B (M.val.map (homOfLE h).op v) =
      (show Γ(G,B) from resRing h r) • frameValue T B (generatorRestrict T h w) := by
  have nat : e.hom.app B (M.val.map (homOfLE h).op v) =
      T.presheaf.map (homOfLE h).op (e.hom.app A v) :=
    PresheafOfModules.naturality_apply e.hom.val (homOfLE h).op _
  exact nat.trans ((congrArg (T.presheaf.map (homOfLE h).op) rel).trans
    (Scheme.Modules.map_smul T (homOfLE h) r (frameValue T A w)))

theorem canonical_exponent [CharZero k] (d : ℤ) (e : omega k ≅ cutTwist (inclusion k) d) :
    d = -1 := by
  let i := inclusion k
  let T := cutTwist i d
  let z := ratioUnit i (position p) (position q)
  let P := twistBasis i d (position p)
  let Q := twistBasis i d (position q)
  let P' := generatorRestrict T (show W k ≤ U k from inf_le_left) P
  let Q' := generatorRestrict T (show W k ≤ V k from inf_le_right) Q
  let w := frameValue T (W k) Q'
  have hu : z.val = inversePivot k := ratioUnit_val i (position p) (position q)
  obtain ⟨c,hc⟩ := p_image k d e
  obtain ⟨a,na,ha⟩ := q_image k d e
  have tr : frameValue T (W k) P' = (z^d).val • w := twist_transition i (position p) (position q) d
  let b := -qDelta k * constants k (V k) c.val
  have nb : ¬ ratio i q p ∣ b := by
    rintro ⟨t,ht⟩
    have u : IsUnit (evaluateBoundary k (constants k (V k) c.val)) :=
      (c.isUnit.map (constants k (V k))).map (evaluateBoundary k)
    have eq := congrArg (evaluateBoundary k) ht
    change evaluateBoundary k (-qDelta k * constants k (V k) c.val) =
      evaluateBoundary k (ratio (inclusion k) q p * t) at eq
    rw [map_mul,map_neg,boundary_delta_one,map_mul,boundary_pivot_zero,zero_mul,neg_one_mul,
      neg_eq_zero] at eq
    exact u.ne_zero eq
  have eq : right k a = (z^(d+1)).val * right k b := by
    have hp := image_res (show W k ≤ U k from inf_le_left) e (pVolume k)
      (constants k (U k) c.val) P hc
    have hq := image_res (show W k ≤ V k from inf_le_right) e (qVolume k) a Q ha
    have lc : left k (constants k (U k) c.val) = right k (constants k (V k) c.val) :=
      (constants_res k (show W k ≤ U k from inf_le_left) _).trans
        (constants_res k (show W k ≤ V k from inf_le_right) _).symm
    have hw : right k a • w = (inversePivot k * right k (-qDelta k)) •
        (left k (constants k (U k) c.val) • ((z^d).val • w)) :=
      hq.symm.trans ((congrArg (e.hom.app (W k)) (volume_transition k)).trans
        ((Scheme.Modules.Hom.app_smul e.hom _ _).trans
          (congrArg ((inversePivot k * right k (-qDelta k)) • ·)
            (hp.trans (congrArg ((left k (constants k (U k) c.val)) • ·) tr)))))
    apply (frameScale T (W k) Q').injective
    change right k a • w = ((z^(d+1)).val * right k b) • w
    have rb : right k b = right k (-qDelta k) * right k (constants k (V k) c.val) :=
      map_mul (right k) _ _
    rw [hw,lc,zpow_add,zpow_one,Units.val_mul,hu,rb]
    simp only [← mul_smul]
    congr 1
    ac_rfl
  letI := integral k
  obtain ⟨x,hx⟩ := common_point k
  letI : Nonempty (W k) := ⟨⟨x,hx 0,hx 1⟩⟩
  have zero := exponent_zero (right k)
    (map_injective_of_isIntegral (member k) (homOfLE inf_le_right))
    (ratio i q p) a b na nb z hu.symm (d+1) eq
  omega

theorem canonical [IsAlgClosed k] [CharZero k] :
    Nonempty (omega k ≅ cutTwist (inclusion k) (-1)) := by
  let X := member k
  letI := smooth_three k
  have inv : IsInvertible X.presheaf X.ringCatIsSheaf (omega k) :=
    (isInvertible_iff_algebraicGeometry _ _ _).2
      (Stacks.Discriminant.isInvertible_relativeDifferentialForms (structureMap k) 3)
  obtain ⟨d,hd⟩ := twist_surjective k (X.picardClass (omega k) inv)
  obtain ⟨e⟩ := (X.picardClass_eq_iff _ _ inv _).1 ((twistHom_apply (inclusion k) d).symm.trans hd).symm
  obtain rfl := canonical_exponent k d e
  exact ⟨e⟩

end
end FanoThreefolds.PanelE.GenusTwelve.Reference
