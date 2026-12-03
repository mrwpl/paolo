import FanoThreefolds.RecognitionSectionsIntersection
import FanoThreefolds.RecognitionHilbert
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.EulerCharacteristicComparison
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HyperplaneTwistSequence
import StacksFrontier.AlgebraicGeometry.Variety.Curve.DivisorDegree
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DivisorIntersectionProper

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.Ample (tensorPowModule tensorPowModuleOneIso tensorPowModuleAddIso tensorPowModuleZeroIso)

universe u
namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance recognitionSectionsCurveMonoidal
    (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

private theorem cutPowerSequence {X : Scheme.{u}} (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H] (t : H.sections)
    (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property t) (n : ℤ) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj H
    letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
    ∃ (f : tensorPowModule X H (n - 1) ⟶ tensorPowModule X H n)
      (g : tensorPowModule X H n ⟶ (Scheme.Modules.pushforward i).obj (tensorPowModule D.subscheme G n))
      (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact := by
  let D := zeroScheme X H (t.eval (op ⊤))
  let i := D.subschemeι
  let G := (Scheme.Modules.pullback i).obj H
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  let P := tensorPowModule X H
  obtain ⟨w, hseq⟩ := shortExact_zeroScheme_twist_of_isRegularSection X H t reg (P (n - 1))
  let S := ShortComplex.mk _ _ w
  let e : (P (n - 1) ⊗ H : X.Modules) ≅ P n :=
    whiskerLeftIso _ (tensorPowModuleOneIso X H).symm ≪≫ tensorPowModuleAddIso X H (n - 1) 1 ≪≫
      eqToIso (congrArg P (sub_add_cancel n 1))
  let b := (Scheme.Modules.pushforward i).mapIso ((Scheme.Modules.pullback i).mapIso e ≪≫
    Stacks.AlgebraicGeometry.HyperplaneTwistSequence.pullbackTensorPowModuleIntIso i H n)
  let f : P (n - 1) ⟶ P n := S.f ≫ e.hom
  let g : P n ⟶ (Scheme.Modules.pushforward i).obj (tensorPowModule D.subscheme G n) := e.inv ≫ S.g ≫ b.hom
  have w' : f ≫ g = 0 := by
    change (S.f ≫ e.hom) ≫ e.inv ≫ S.g ≫ b.hom = 0
    rw [Category.assoc, e.hom_inv_id_assoc, ← Category.assoc, S.zero, Limits.zero_comp]
  refine ⟨f, g, w', ShortComplex.shortExact_of_iso (S₁ := S) ?_ hseq⟩
  exact ShortComplex.isoMk (Iso.refl _) e b (by simp [f]) (by simp [g])

private noncomputable abbrev powerEuler {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (n : ℤ) : ℤ := @eulerCharacteristic k _ X s _ (tensorPowModule X H n)
      (AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s _)

private theorem cutEuler {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    [IsProper s] (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] (t : H.sections)
    (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property t) (n : ℤ) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj H
    letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
    powerEuler (i ≫ s) G n = powerEuler s H n - powerEuler s H (n - 1) := by
  let D := zeroScheme X H (t.eval (op ⊤))
  let i := D.subschemeι
  let G := (Scheme.Modules.pullback i).obj H
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  let A := tensorPowModule X H (n - 1)
  let B := tensorPowModule X H n
  let C := tensorPowModule D.subscheme G n
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI hA : A.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s A
  letI hB : B.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s B
  letI hC : C.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k (i ≫ s) C
  obtain ⟨f, g, w, seq⟩ := cutPowerSequence H t reg n
  letI hP : ((Scheme.Modules.pushforward i).obj C).IsCoherent :=
    Stacks.AlgebraicGeometry.ProperMapping.isCoherent_X₃_of_shortExact_modules seq hA hB
  have hadd : eulerCharacteristic k s B = eulerCharacteristic k s A +
      eulerCharacteristic k s ((Scheme.Modules.pushforward i).obj C) :=
    eulerCharacteristic_add_of_shortExact k s seq
  have hpush := eulerCharacteristic_pushforward_of_isClosedImmersion k i s C hC hP
  change eulerCharacteristic k (i ≫ s) C = eulerCharacteristic k s B - eulerCharacteristic k s A
  omega

private theorem cutCohomologyVanishes {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] (t : H.sections)
    (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property t) (n : ℤ) (q : ℕ)
    (ha : Subsingleton (cohomologyOverField k s (tensorPowModule X H n) q))
    (hb : Subsingleton (cohomologyOverField k s (tensorPowModule X H (n - 1)) (q + 1))) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj H
    letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
    Subsingleton (cohomologyOverField k (i ≫ s) (tensorPowModule D.subscheme G n) q) := by
  let D := zeroScheme X H (t.eval (op ⊤))
  let i := D.subschemeι
  let G := (Scheme.Modules.pullback i).obj H
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  obtain ⟨f, g, w, seq⟩ := cutPowerSequence H t reg n
  obtain ⟨δ, _, _, exact₂, _⟩ := exists_cohomologyOverField_longExactSequence k s seq
  have sur : Function.Surjective (cohomologyOverFieldMap k s g q).hom :=
    fun y => (exact₂ q y).mp (hb.elim _ _)
  apply (cohomologyOverFieldPushforwardIsoOfIsClosedImmersion k i s (tensorPowModule D.subscheme G n) q).toLinearEquiv.toEquiv.subsingleton_congr.mpr
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := sur a
  obtain ⟨y, rfl⟩ := sur b
  exact congrArg (cohomologyOverFieldMap k s g q).hom (ha.elim x y)

private theorem cutH0Rank {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] (t : H.sections)
    (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property t) (n : ℤ)
    (ha : Subsingleton (cohomologyOverField k s (tensorPowModule X H (n - 1)) 0))
    (hb : Subsingleton (cohomologyOverField k s (tensorPowModule X H (n - 1)) 1)) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj H
    letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
    Module.finrank k (cohomologyOverField k (i ≫ s) (tensorPowModule D.subscheme G n) 0) =
      Module.finrank k (cohomologyOverField k s (tensorPowModule X H n) 0) := by
  let D := zeroScheme X H (t.eval (op ⊤))
  let i := D.subschemeι
  let G := (Scheme.Modules.pullback i).obj H
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  obtain ⟨f, g, w, seq⟩ := cutPowerSequence H t reg n
  obtain ⟨δ, _, exact₁, exact₂, _⟩ := exists_cohomologyOverField_longExactSequence k s seq
  have bij : Function.Bijective (cohomologyOverFieldMap k s g 0).hom := by
    refine ⟨(injective_iff_map_eq_zero _).2 ?_, fun y => (exact₂ 0 y).mp (hb.elim _ _)⟩
    intro x hx
    obtain ⟨y, rfl⟩ := (exact₁ 0 x).mp hx
    rw [ha.elim y 0]
    exact map_zero _
  exact (finrank_cohomologyOverField_pushforward_of_isClosedImmersion k i s (tensorPowModule D.subscheme G n) 0).trans
    (LinearEquiv.ofBijective _ bij).finrank_eq.symm

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
  [IsProjectiveVariety k s] [Smooth s] (hd : topologicalKrullDim X = 3)
  (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] [IsAlgClosed k] [CharZero k]
  (ample : Scheme.Modules.IsAmple X H) (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
  (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3)

include hd ample square cube in
private theorem firstFourEuler : powerEuler s H 1 = 5 ∧ powerEuler s H 0 = 1 ∧
    powerEuler s H (-1) = 0 ∧ powerEuler s H (-2) = -1 := by
  have value (n : ℤ) : 2 * powerEuler s H n = (n + 1)^3 + (n + 1) :=
    recognitionEulerPolynomial s hd H ample square cube n
  have h₁ := value 1
  have h₀ := value 0
  have hm := value (-1)
  have h₂ := value (-2)
  norm_num at h₁ h₀ hm h₂
  exact ⟨by omega, by omega, by omega, by omega⟩

include hd ample square cube in
/-- Every regular intersection of two members of the polarization has dimension one,
one-dimensional global functions and arithmetic genus one. Its restricted polarization
has degree three. These conclusions also hold for reducible or nonreduced intersections. -/
theorem recognitionRegularSectionCurve (t : H.sections)
    (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property t) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj H
    letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
    ∀ z : G.sections, IsRegularSection D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.property z →
      let C := zeroScheme D.subscheme G (z.eval (op ⊤))
      let j := C.subschemeι
      let q := j ≫ i ≫ s
      let N := (Scheme.Modules.pullback j).obj G
      letI : Stacks.Ample.IsInvertibleModule C.subscheme N := isInvertible_pullbackObj j G
      ∃ d : topologicalKrullDim C.subscheme = 1,
        Module.finrank k (cohomologyOverField k q (SheafOfModules.unit C.subscheme.ringCatSheaf) 0) = 1 ∧
        Module.finrank k (cohomologyOverField k q (SheafOfModules.unit C.subscheme.ringCatSheaf) 1) = 1 ∧
        genus q = 1 ∧ invertibleCurveDegree k q d.le N = 3 := by
  intro D i G
  let p := i ≫ s
  letI : IsProper p := inferInstanceAs (IsProper (D.subschemeι ≫ s))
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  change ∀ z : G.sections, IsRegularSection D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.property z → _
  intro z hz
  let C := zeroScheme D.subscheme G (z.eval (op ⊤))
  let j := C.subschemeι
  let q := j ≫ p
  let N := (Scheme.Modules.pullback j).obj G
  let O := SheafOfModules.unit C.subscheme.ringCatSheaf
  letI : IsProper q := inferInstanceAs (IsProper (C.subschemeι ≫ p))
  letI : LocallyOfFiniteType q := IsProper.toLocallyOfFiniteType
  letI : Stacks.Ample.IsInvertibleModule C.subscheme N := isInvertible_pullbackObj j G
  letI : Stacks.Divisors.IsEffectiveCartierDivisor D := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).mpr reg
  letI : Stacks.Divisors.IsEffectiveCartierDivisor C := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection D.subscheme G z).mpr hz
  have dD : topologicalKrullDim D.subscheme ≤ 2 :=
    topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k s (𝟙 X) 2 hd.le D
  have dC : topologicalKrullDim C.subscheme ≤ 1 :=
    topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k p (𝟙 D.subscheme) 1 dD C
  have neg (m : ℕ) (hm : 0 < m) (a : ℕ) (ha : a ≠ 3) :=
    recognitionNegativeCohomology s hd (tensorPowModule X H (m : ℤ))
      (Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H m hm
        ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).mp ample))
      (recognitionInversePowerIsoDual H m).some a ha
  have vD (a : ℕ) (ha : a ≤ 1) : Subsingleton (cohomologyOverField k p (tensorPowModule D.subscheme G (-1)) a) :=
    cutCohomologyVanishes s H t reg (-1) a (neg 1 (by decide) a (by omega))
      (neg 2 (by decide) (a + 1) (by omega))
  have d0 := (recognitionMemberStructureLow s hd H ample square t reg).1
  have rank0 : Module.finrank k (cohomologyOverField k q O 0) = 1 :=
    (finrank_cohomologyOverField_eq_of_iso k q (tensorPowModuleZeroIso C.subscheme N) 0).symm.trans
      ((cutH0Rank p G z hz 0 (vD 0 (by decide)) (vD 1 (by decide))).trans
        ((finrank_cohomologyOverField_eq_of_iso k p (tensorPowModuleZeroIso D.subscheme G) 0).trans d0))
  let eX := powerEuler s H
  let eD := powerEuler p G
  let eC := powerEuler q N
  have stepD (n : ℤ) : eD n = eX n - eX (n - 1) := cutEuler s H t reg n
  have stepC (n : ℤ) : eC n = eD n - eD (n - 1) := cutEuler p G z hz n
  obtain ⟨xp, xz, xm, xn⟩ := firstFourEuler s hd H ample square cube
  change eX 1 = 5 at xp
  change eX 0 = 1 at xz
  change eX (-1) = 0 at xm
  change eX (-2) = -1 at xn
  have dz : eD 0 = 1 := (stepD 0).trans (by change eX 0 - eX (-1) = 1; omega)
  have dm : eD (-1) = 1 := (stepD (-1)).trans (by change eX (-1) - eX (-2) = 1; omega)
  have dp : eD 1 = 4 := (stepD 1).trans (by change eX 1 - eX 0 = 4; omega)
  letI : N.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k q N
  letI : O.IsCoherent := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k q
  letI (n : ℤ) : (tensorPowModule C.subscheme N n).IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k q _
  have cz : eulerCharacteristic k q O = 0 := by
    apply (eulerCharacteristic_eq_of_iso k q (tensorPowModuleZeroIso C.subscheme N)).symm.trans
    exact (stepC 0).trans (by change eD 0 - eD (-1) = 0; omega)
  have cp : eulerCharacteristic k q N = 3 := by
    apply (eulerCharacteristic_eq_of_iso k q (tensorPowModuleOneIso C.subscheme N)).symm.trans
    exact (stepC 1).trans (by change eD 1 - eD 0 = 3; omega)
  have trunc := eulerCharacteristic_eq_sub_of_isZero k q O fun n hn =>
    isZero_cohomologyOverField_of_topologicalKrullDim_le' k q O (d := 1) dC (by omega)
  have rank1 : Module.finrank k (cohomologyOverField k q O 1) = 1 := by omega
  have dim : topologicalKrullDim C.subscheme = 1 := by
    apply le_antisymm dC
    by_contra! hsmall
    haveI : Subsingleton (cohomologyOverField k q O 1) := ModuleCat.subsingleton_of_isZero
      (isZero_cohomologyOverField_of_topologicalKrullDim_le' k q O (d := 0) (dim_le_zero_of_lt_one hsmall) (by decide))
    have : Module.finrank k (cohomologyOverField k q O 1) = 0 := Module.finrank_zero_of_subsingleton
    omega
  refine ⟨dim, rank0, rank1, ?_, ?_⟩
  · exact (structureSheafCohomologyIsoCohomologyOverField k q 1).toLinearEquiv.finrank_eq.trans rank1
  · change invertibleCurveDegree k q dim.le N = 3
    rw [invertibleCurveDegree_eq_eulerCharacteristic_sub k q dim.le N]
    change eulerCharacteristic k q N - eulerCharacteristic k q O = 3
    omega

end FanoThreefolds
