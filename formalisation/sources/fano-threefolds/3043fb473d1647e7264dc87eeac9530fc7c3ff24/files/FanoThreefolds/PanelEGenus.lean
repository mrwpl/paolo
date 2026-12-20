import FanoThreefolds.RecognitionTwists
import FanoThreefolds.RecognitionSectionsCohomology
import FanoThreefolds.QuadricsNumericsPolynomial
import FanoThreefolds.PanelETarget
import FanoThreefolds.PanelGRankOneAssembly

section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.Ample (tensorPowModule tensorPowModuleAddIso tensorPowModuleOneIso)

universe u

namespace FanoThreefolds.PanelE

@[instance_reducible] noncomputable local instance panelEGenusCohomologyMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
  [v : IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3)
  (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] (anti : H ≅ sheafDual (canonicalBundle s))

include dim anti in
/-- For the anticanonical polarization, tensoring with top forms lowers every integral power by one. -/
theorem anticanonicalPowerCanonicalShift (n : ℤ) :
    Nonempty (canonicalBundle s ⊗ tensorPowModule X H n ≅ tensorPowModule X H (n - 1)) := by
  let W := canonicalBundle s
  let P := tensorPowModule X H
  letI : MMP.Mori.IsVariety k s := v.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 W :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ W).2
      (Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3)
  let evaluate : sheafDual W ⊗ W ≅ 𝟙_ X.Modules :=
    @asIso _ _ _ _ (Stacks.SheafOfModules.evaluation X.presheaf X.ringCatSheaf.2 W)
      (Stacks.SheafOfModules.Invertible.isIso_evaluation X.presheaf X.ringCatSheaf.2 W)
  let cancel : P 1 ⊗ W ≅ 𝟙_ X.Modules :=
    whiskerRightIso (tensorPowModuleOneIso X H ≪≫ anti) W ≪≫ evaluate
  let inverse : W ≅ P (-1) :=
    Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf X.presheaf X.ringCatSheaf.2
      (P 1) W cancel ≪≫ (recognitionInversePowerIsoDual H 1).some.symm
  exact ⟨whiskerRightIso inverse (P n) ≪≫ tensorPowModuleAddIso X H (-1) n ≪≫
    eqToIso (congrArg P (by omega : -1 + n = n - 1))⟩

include dim anti in
/-- Positive ordinary cohomology of every nonnegative anticanonical power vanishes over the base field. -/
theorem anticanonicalPowerHigherVanishing [CharZero k] (ample : Scheme.Modules.IsAmple X H)
    (n : ℕ) (q : ℕ) (hq : 0 < q) :
    Subsingleton (cohomologyOverField k s (tensorPowModule X H (n : ℤ)) q) := by
  let P := tensorPowModule X H
  let shift : canonicalBundle s ⊗ P ((n + 1 : ℕ) : ℤ) ≅ P (n : ℤ) :=
    (anticanonicalPowerCanonicalShift s dim H anti ((n + 1 : ℕ) : ℤ)).some ≪≫
      eqToIso (congrArg P (by omega : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ)))
  exact recognitionCanonicalTwistVanishing s dim (P ((n + 1 : ℕ) : ℤ))
    (Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H (n+1) (Nat.succ_pos n)
      ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).1 ample)) shift q hq

include dim anti in
/-- The vanishing on the actual sheaf, transported out of its first tensor power. -/
theorem anticanonicalHigherVanishing [CharZero k] (ample : Scheme.Modules.IsAmple X H)
    (q : ℕ) (hq : 0 < q) : Subsingleton (cohomologyOverField k s H q) :=
  (cohomologyOverFieldIso k s (tensorPowModuleOneIso X H) q).toLinearEquiv.toEquiv.subsingleton_congr.mp
    (anticanonicalPowerHigherVanishing s dim H anti ample 1 q hq)

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.Ample (tensorPowModule tensorPowModuleOneIso tensorPowModuleZeroIso)

universe u

namespace FanoThreefolds.PanelE

@[instance_reducible] noncomputable local instance panelEGenusEulerMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- The third difference between the four occurrences of Serre-dual Euler values reads the
degree-three coefficient of the Euler polynomial. -/
private theorem centralDifference (p : Polynomial ℚ) (degree : p.natDegree ≤ 3) :
    p.eval 1 - 3 * p.eval 0 + 3 * p.eval (-1) - p.eval (-2) = 6 * p.coeff 3 := by
  have expansion (z : ℚ) : p.eval z =
      p.coeff 0 + p.coeff 1 * z + p.coeff 2 * z ^ 2 + p.coeff 3 * z ^ 3 := by
    rw [Polynomial.eval_eq_sum_range' (n := 4) (by omega : p.natDegree < 4) z]
    simp [Finset.sum_range_succ]
  rw [expansion 1, expansion 0, expansion (-1), expansion (-2)]
  ring

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
  (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3)
  (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] (anti : H ≅ sheafDual (canonicalBundle s))
  (ample : Scheme.Modules.IsAmple X H)

include dim anti ample in
/-- The actual anticanonical volume equals twice the dimension of the global sections minus six.
The computation uses the four twists −2, −1, 0, 1 of the anticanonical line bundle. -/
theorem anticanonicalVolume_eq_twice_sections_sub_six :
    selfIntersectionNumber k s (𝟙 X) 3 dim.le H =
      2 * (Module.finrank k (globalSectionsOverField k s H) : ℤ) - 6 := by
  let P := tensorPowModule X H
  letI (j : ℤ) : (P j).IsCoherent := SheafOfModules.isCoherent_of_isInvertible k s (P j)
  let χ (j : ℤ) := eulerCharacteristic k s (P j)
  let h : ℤ := Module.finrank k (globalSectionsOverField k s H)
  let d : ℤ := selfIntersectionNumber k s (𝟙 X) 3 dim.le H
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  have rank0 : Module.finrank k (cohomologyOverField k s (P 0) 0) = 1 :=
    (finrank_cohomologyOverField_eq_of_iso k s (tensorPowModuleZeroIso X H) 0).trans
      (recognitionConstantRank s)
  have rank1 : (Module.finrank k (cohomologyOverField k s (P 1) 0) : ℤ) = h := by
    change (Module.finrank k (cohomologyOverField k s (P 1) 0) : ℤ) =
      (Module.finrank k (globalSectionsOverField k s H) : ℤ)
    exact_mod_cast (finrank_cohomologyOverField_eq_of_iso k s (tensorPowModuleOneIso X H) 0).trans
      (finrank_globalSectionsOverField k s H).symm
  have chiZero : χ 0 = 1 := by
    have z := recognitionEulerSingle s (P 0) 0 (fun q hq =>
      anticanonicalPowerHigherVanishing s dim H anti ample 0 q (Nat.pos_of_ne_zero hq))
    simpa only [pow_zero, one_mul, rank0, Nat.cast_one] using z
  have chiOne : χ 1 = h := by
    have z := recognitionEulerSingle s (P 1) 0 (fun q hq =>
      anticanonicalPowerHigherVanishing s dim H anti ample 1 q (Nat.pos_of_ne_zero hq))
    exact (by simpa only [pow_zero,one_mul] using z :
      eulerCharacteristic k s (P 1) = (Module.finrank k (cohomologyOverField k s (P 1) 0) : ℤ)).trans rank1
  have positive (t : ℕ) (ht : 0 < t) : Stacks.Ample.IsAmple X (P (t : ℤ)) :=
    Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H t ht
      ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).1 ample)
  have chiMinusOne : χ (-1) = -1 := by
    let shift : canonicalBundle s ⊗ P 1 ≅ SheafOfModules.unit X.ringCatSheaf :=
      (anticanonicalPowerCanonicalShift s dim H anti 1).some ≪≫ tensorPowModuleZeroIso X H
    have z := recognitionEulerNegativeDual s dim (P 1) (positive 1 (by decide))
      (recognitionInversePowerIsoDual H 1).some shift
    rw [recognitionConstantRank s] at z
    exact z
  have chiMinusTwo : χ (-2) = -h := by
    let shift : canonicalBundle s ⊗ P 2 ≅ P 1 := (anticanonicalPowerCanonicalShift s dim H anti 2).some
    have z := recognitionEulerNegativeDual s dim (P 2) (positive 2 (by decide))
      (recognitionInversePowerIsoDual H 2).some shift
    exact z.trans (congrArg Neg.neg rank1)
  obtain ⟨p, degree, values, volume⟩ := tensorEulerPolynomialWithDegree s 3 dim H
  have val (n : ℤ) : p.eval (n : ℚ) = (χ n : ℚ) := by
    let N := Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 H n
    let e : N ≅ P n := Stacks.PowerFamilyBridge.tensorPowerModuleIso X H n
    exact (values n).trans (congrArg (fun t : ℤ => (t : ℚ))
      (@eulerCharacteristic_eq_of_iso k _ X s _ N (P n)
        (SheafOfModules.isCoherent_of_isInvertible k s N)
        (SheafOfModules.isCoherent_of_isInvertible k s (P n)) e))
  have atOne : p.eval 1 = (h : ℚ) := by
    simpa only [Int.cast_one, chiOne] using val 1
  have atZero : p.eval 0 = 1 := by
    simpa only [Int.cast_zero, chiZero, Int.cast_one] using val 0
  have atMinusOne : p.eval (-1) = -1 := by
    simpa only [Int.cast_neg, Int.cast_one, chiMinusOne] using val (-1)
  have atMinusTwo : p.eval (-2) = -(h : ℚ) := by
    simpa only [Int.cast_neg, Int.cast_ofNat, chiMinusTwo] using val (-2)
  have lead : (d : ℚ) = 6 * p.coeff 3 := by
    simpa only [show Nat.factorial 3 = 6 by decide, Nat.cast_ofNat] using volume
  have difference := centralDifference p (Polynomial.natDegree_le_iff_degree_le.mpr degree)
  rw [atOne, atZero, atMinusOne, atMinusTwo] at difference
  have formula : (d : ℚ) = 2 * (h : ℚ) - 6 := by linarith only [lead, difference]
  change d = 2 * h - 6
  exact_mod_cast formula

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory

universe u

namespace FanoThreefolds.PanelE

/-- At numerical Picard number and exact index one, the actual inverse canonical sheaf
generates the integral Picard group. -/
theorem indexOneAnticanonicalGenerator {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ L : X.picardGroup, X.picardClass A a = r • L} 1 →
    Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass A a)) := by
  let A := sheafDual (canonicalBundle s)
  letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
  refine fun ample rho index => ?_
  obtain ⟨H, h, _, gen, r, _, _, root, greatest⟩ :=
    PanelG.rankOneReductionStatement_proved k X s dim ample rho
  have same : r = 1 := greatest.unique index
  have coeff := (tensorPowerIso_iff_picardClass_eq_zsmul A H a h r).1 root
  rw [same,one_zsmul] at coeff
  change Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass A a))
  rw [coeff]
  exact gen

/-- The numerical genus of an index-one Fano threefold, with respect to its actual
anticanonical line bundle over the original field. -/
theorem genusNumericsStatement_proved : GenusNumericsStatement.{u} := by
  refine fun k _ _ _ X s _ _ dim ample rho index => ?_
  let A := sheafDual (canonicalBundle s)
  letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  letI : A.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k s A
  have generator := indexOneAnticanonicalGenerator s dim ample rho index
  refine ⟨generator, recognitionSectionsFinite s A,
    anticanonicalHigherVanishing s dim A (Iso.refl A) ample, ?_⟩
  let h : ℤ := Module.finrank k (globalSectionsOverField k s A)
  let d : ℤ := selfIntersectionNumber k s (𝟙 X) 3 dim.le A
  have vol : d = 2*h - 6 :=
    anticanonicalVolume_eq_twice_sections_sub_six s dim A (Iso.refl A) ample
  have positive : 0 < d := selfIntersectionNumber_pos k s (𝟙 X) 3 dim A ample
  refine ⟨h - 2,by omega,?_,?_⟩
  · change d = 2 * (h - 2) - 2
    omega
  · change h = h - 2 + 2
    omega

end FanoThreefolds.PanelE

end
