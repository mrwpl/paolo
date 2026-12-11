import FanoThreefolds.CubicInvariantsProposal
import FanoThreefolds.Cubic

open CategoryTheory AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open Stacks.SheafOfModules (schemeTensor schemeTensorPower isInvertible_schemeTensor
  isInvertible_schemeTensorPower picardClass_schemeTensor picardClass_schemeTensorPower)

universe u

namespace FanoThreefolds

/-- Taking an integer tensor root of a specified line bundle is equivalent to the
corresponding divisibility equation with the specified root's class in the Picard group. -/
theorem tensorPowerIso_iff_picardClass_eq_zsmul {X : Scheme.{u}} (A L : X.Modules)
    (hA : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf A)
    (hL : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L) (r : ℤ) :
    Nonempty (A ≅ schemeTensorPower X L hL r) ↔ X.picardClass A hA = r • X.picardClass L hL := by
  have eq_iff := X.picardClass_eq_iff A (schemeTensorPower X L hL r) hA
    (isInvertible_schemeTensorPower X L hL r)
  have power := picardClass_schemeTensorPower X L hL r
  exact ⟨fun e => (eq_iff.mpr e).trans power, fun h => eq_iff.mp (h.trans power.symm)⟩

/-- Trilinearity scales the actual threefold self-intersection by the cube of the
integer relating the two Picard classes. -/
theorem cube_of_picardClass_eq_zsmul {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (hd : topologicalKrullDim X ≤ 3)
    (A L : X.Modules) [hA : Stacks.Ample.IsInvertibleModule X A]
    [hL : Stacks.Ample.IsInvertibleModule X L] (r : ℤ)
    (h : X.picardClass A hA = r • X.picardClass L hL) :
    selfIntersectionNumber k s (𝟙 X) 3 hd A = r ^ 3 * selfIntersectionNumber k s (𝟙 X) 3 hd L := by
  let B := picardIntersection k s (𝟙 X) 3 hd
  have evalA : B (fun _ => X.picardClass A hA) = selfIntersectionNumber k s (𝟙 X) 3 hd A :=
    picardIntersection_picardClass k s (𝟙 X) 3 hd (fun _ => A)
  have evalL : B (fun _ => X.picardClass L hL) = selfIntersectionNumber k s (𝟙 X) 3 hd L :=
    picardIntersection_picardClass k s (𝟙 X) 3 hd (fun _ => L)
  rw [← evalA, ← evalL, h]
  simpa using B.map_smul_univ (fun _ => r) (fun _ => X.picardClass L hL)

/-- The actual restricted hyperplane realizes the greatest positive anticanonical
root exponent on every supplied smooth cubic threefold. -/
theorem cubicIndexTwoStatement_proved : CubicIndexTwoStatement.{u} := by
  intro k _ _ _ X j _ F hF hJ hs
  let s := j ≫ projToSpecCoeff k 4
  let H := restrictedTwist j 1
  let A := sheafDual (canonicalBundle s)
  obtain ⟨_, _, _, hd, hp, hH, _, hA, _, _, square, _, _, volume⟩ :=
    cubicThreefoldStatement_proved k X j F hF hJ hs
  letI : IsProper s := hp
  letI : Stacks.Ample.IsInvertibleModule X A := hA
  have hHp : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry X.presheaf X.ringCatIsSheaf H).2 hH
  have hAp : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf A :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry X.presheaf X.ringCatIsSheaf A).2 hA
  have twice : X.picardClass A hAp = (2 : ℤ) • X.picardClass H hHp := calc
    X.picardClass A hAp =
        X.picardClass (schemeTensor X H H) (isInvertible_schemeTensor X H H hHp hHp) :=
      (X.picardClass_eq_iff A _ hAp _).mpr square
    _ = X.picardClass H hHp + X.picardClass H hHp := picardClass_schemeTensor X H H hHp hHp
    _ = (2 : ℤ) • X.picardClass H hHp := (two_zsmul _).symm
  refine ⟨hHp, (tensorPowerIso_iff_picardClass_eq_zsmul A H hAp hHp 2).2 twice, ?_⟩
  intro r _ L hL root
  letI : Stacks.Ample.IsInvertibleModule X L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry X.presheaf X.ringCatIsSheaf L).1 hL
  have multiple := (tensorPowerIso_iff_picardClass_eq_zsmul A L hAp hL r).1 root
  have divides : r ^ 3 ∣ (24 : ℤ) :=
    ⟨selfIntersectionNumber k s (𝟙 X) 3 hd.le L,
      volume.symm.trans (cube_of_picardClass_eq_zsmul s hd.le A L r multiple)⟩
  have upper := Int.le_of_dvd (by decide : 0 < (24 : ℤ)) divides
  by_contra h
  have hr : (3 : ℤ) ≤ r := by omega
  exact (by decide : ¬ ((3 : ℤ) ^ 3 ≤ 24)) ((pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 3) hr 3).trans upper)

/-- The greatest positive integer dividing the anticanonical class in the integral
Picard group of the supplied cubic threefold is two. -/
theorem cubicAnticanonicalIndex_isGreatest : OnSmoothCubic.{u} fun k _ X j =>
    let A := sheafDual (canonicalBundle (j ≫ projToSpecCoeff k 4))
    ∃ hA : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf A,
      IsGreatest {r : ℤ | 0 < r ∧ ∃ l : X.picardGroup, X.picardClass A hA = r • l} 2 := by
  intro k _ _ _ X j _ F hF hJ hs
  let A := sheafDual (canonicalBundle (j ≫ projToSpecCoeff k 4))
  let H := restrictedTwist j 1
  obtain ⟨_, _, _, _, _, _, _, hA, _⟩ := cubicThreefoldStatement_proved k X j F hF hJ hs
  have hAp : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf A :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry X.presheaf X.ringCatIsSheaf A).2 hA
  obtain ⟨hH, square, bound⟩ := cubicIndexTwoStatement_proved k X j F hF hJ hs
  refine ⟨hAp, ⟨by decide, X.picardClass H hH,
    (tensorPowerIso_iff_picardClass_eq_zsmul A H hAp hH 2).1 square⟩, ?_⟩
  rintro r ⟨hr, l, hl⟩
  obtain ⟨L, hL, he⟩ := Stacks.SheafOfModules.exists_picardClass_eq X.presheaf X.ringCatIsSheaf l
  apply bound r hr L hL
  apply (tensorPowerIso_iff_picardClass_eq_zsmul A L hAp hL r).2
  exact hl.trans (congrArg (fun q : X.picardGroup => r • q) he.symm)

end FanoThreefolds
