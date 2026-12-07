import FanoThreefolds.PanelGQuadricTarget
import FanoThreefolds.QuadricsRecognition
import FanoThreefolds.RecognitionGeometryImage
import FanoThreefolds.PanelGIndexBoundVanishing
import FanoThreefolds.DegreeOneRegularPairCartier
import FanoThreefolds.DegreeOneSectionRingCohomology
import FanoThreefolds.PanelBCartierCutDegree
import FanoThreefolds.RecognitionGeneration
import StacksFrontier.AlgebraicGeometry.IrreducibleComponentSubscheme.Basic

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
attribute [local instance] MvPolynomial.gradedAlgebra
open Stacks.Ample (tensorPowModule tensorPowModuleAddIso tensorPowModuleZeroIso tensorPowModuleOneIso)
open Stacks.ProjectiveFromSections (GeneratesStalks)
open Stacks.SheafOfModules (schemeTensorPower)

universe u
namespace FanoThreefolds.PanelG

attribute [local instance] recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance quadricRecognitionMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- Kodaira vanishing for the twists used in the successive Cartier sequences. -/
private theorem indexThreeCanonical {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [hX : IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
    [anti : Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s))]
    (root : Nonempty (sheafDual (canonicalBundle s) ≅ schemeTensorPower X H hH 3)) :
    Nonempty (canonicalBundle s ≅ tensorPowModule X H (-3)) := by
  let P := tensorPowModule X H
  let W := canonicalBundle s
  let A := sheafDual W
  letI : MMP.Mori.IsVariety k s := hX.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 hd
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 W :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ W).2
      (Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3)
  let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 anti
  have coeff := (tensorPowerIso_iff_picardClass_eq_zsmul A H a hH 3).1 root
  obtain ⟨e⟩ := (X.picardClass_eq_iff A (P 3) a _).1
    (coeff.trans (PanelB.DegreeBound.amplePower_picardClass H 3).symm)
  let ev : A ⊗ W ≅ 𝟙_ X.Modules :=
    @asIso _ _ _ _ (Stacks.SheafOfModules.evaluation X.presheaf X.ringCatSheaf.2 W)
      (Stacks.SheafOfModules.Invertible.isIso_evaluation X.presheaf X.ringCatSheaf.2 W)
  let canon : W ≅ P (-3) := Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf
    X.presheaf X.ringCatSheaf.2 (P 3) W (whiskerRightIso e.symm W ≪≫ ev) ≪≫
    (recognitionInversePowerIsoDual H 3).some.symm
  exact ⟨canon⟩

private theorem indexThreeVanishing {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [hX : IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
    [anti : Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s))]
    (ample : Scheme.Modules.IsAmple X H)
    (root : Nonempty (sheafDual (canonicalBundle s) ≅ schemeTensorPower X H hH 3))
    (n : ℤ) (hn : -2 ≤ n) (q : ℕ) (hq : 0 < q) :
    Subsingleton (cohomologyOverField k s (tensorPowModule X H n) q) := by
  let P := tensorPowModule X H
  obtain ⟨canon⟩ := indexThreeCanonical s hd H hH root
  let m := (3+n).toNat
  have hm : 0 < m := by dsimp [m]; omega
  let shift : canonicalBundle s ⊗ P (m : ℤ) ≅ P n := whiskerRightIso canon _ ≪≫
    tensorPowModuleAddIso X H (-3) m ≪≫ eqToIso (congrArg P (by dsimp [m]; omega))
  exact recognitionCanonicalTwistVanishing s hd (P (m : ℤ))
    (Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H m hm
      ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).1 ample)) shift q hq

private theorem indexThreeEulerCanonical {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
    [Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s))]
    (ample : Scheme.Modules.IsAmple X H)
    (root : Nonempty (sheafDual (canonicalBundle s) ≅ schemeTensorPower X H hH 3)) :
    letI := SheafOfModules.isCoherent_of_isInvertible k s (tensorPowModule X H (-3))
    eulerCharacteristic k s (tensorPowModule X H (-3)) = -1 := by
  let P := tensorPowModule X H
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  obtain ⟨w⟩ := indexThreeCanonical s hd H hH root
  let e : canonicalBundle s ⊗ P 3 ≅ SheafOfModules.unit X.ringCatSheaf :=
    whiskerRightIso w _ ≪≫ tensorPowModuleAddIso X H (-3) 3 ≪≫ tensorPowModuleZeroIso X H
  letI := SheafOfModules.isCoherent_of_isInvertible k s (P (-3))
  have val := recognitionEulerNegativeDual s hd (P 3)
    (Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H 3 (by decide)
      ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).1 ample))
    (recognitionInversePowerIsoDual H 3).some e
  rw [recognitionConstantRank s] at val
  exact val

/-- Interpolation at 0, −1, −2, −3 gives both the hyperplane cube and the number of sections. -/
private theorem indexThreeNumerics {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
    [Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s))]
    (ample : Scheme.Modules.IsAmple X H)
    (root : Nonempty (sheafDual (canonicalBundle s) ≅ schemeTensorPower X H hH 3)) :
    selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 2 ∧
    Module.finrank k (globalSectionsOverField k s H) = 5 := by
  let P := tensorPowModule X H
  letI (n : ℤ) : (P n).IsCoherent := SheafOfModules.isCoherent_of_isInvertible k s _
  let χ (n : ℤ) := eulerCharacteristic k s (P n)
  obtain ⟨one, roots⟩ := eulerValuesOfAnticanonicalRoot s hd H hH ample 3 (by decide) root
  obtain ⟨p, deg, values, volume⟩ := tensorEulerPolynomialWithDegree s 3 hd H
  have bound := Polynomial.natDegree_le_iff_degree_le.mpr deg
  have sample (j : ℤ) : p.coeff 0 + p.coeff 1 * (j : ℚ) + p.coeff 2 * (j : ℚ)^2 +
      p.coeff 3 * (j : ℚ)^3 = (χ j : ℚ) := by
    let N := Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 H j
    let e : N ≅ P j := Stacks.PowerFamilyBridge.tensorPowerModuleIso X H j
    have eval := (values j).trans (congrArg (fun z : ℤ => (z : ℚ))
      (@eulerCharacteristic_eq_of_iso k _ X s _ N (P j)
        (SheafOfModules.isCoherent_of_isInvertible k s N) _ e))
    rw [Polynomial.eval_eq_sum_range' (n := 4) (by omega : p.natDegree < 4) (j : ℚ)] at eval
    simpa [Finset.sum_range_succ, χ] using eval
  have atZero : χ 0 = 1 := one
  have r₁ : χ (-1) = 0 := roots 1 (by decide) (by decide)
  have r₂ : χ (-2) = 0 := roots 2 (by decide) (by decide)
  have r₃ : χ (-3) = -1 := indexThreeEulerCanonical s hd H hH ample root
  have a := sample 0
  have b := sample (-1)
  have c := sample (-2)
  have d := sample (-3)
  have e := sample 1
  rw [atZero] at a
  rw [r₁] at b
  rw [r₂] at c
  rw [r₃] at d
  norm_num at a b c d e
  have coeff : (6 : ℚ) * p.coeff 3 = 2 := by linarith only [a,b,c,d]
  have four : (χ 1 : ℚ) = 5 := by linarith only [a,b,c,d,e]
  constructor
  · have cubeQ : (selfIntersectionNumber k s (𝟙 X) 3 hd.le H : ℚ) = 2 :=
      volume.trans (by simpa [Nat.factorial] using coeff)
    exact_mod_cast cubeQ
  · have val := recognitionEulerSingle s (P 1) 0 (fun q hq =>
      indexThreeVanishing s hd H hH ample root 1 (by decide) q (Nat.pos_of_ne_zero hq))
    simp only [pow_zero, one_mul] at val
    have rank : (Module.finrank k (cohomologyOverField k s (P 1) 0) : ℤ) = 5 :=
      val.symm.trans (by exact_mod_cast four : χ 1 = 5)
    rw [finrank_globalSectionsOverField, ← finrank_cohomologyOverField_eq_of_iso k s (tensorPowModuleOneIso X H) 0]
    exact_mod_cast rank

section Curve

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
attribute [local instance] fixedCurve_tensor_coherent

/-- A nonzero subsheaf of the dualizing sheaf on a genus-zero curve has negative Euler characteristic. -/
private theorem negativeEulerOfDualizingSubsheaf {k : Type u} [Field k] {C : Scheme.{u}}
    (f : C ⟶ Spec (.of k)) [IsProper f] (hd : topologicalKrullDim C ≤ 1) (hgen : genus f = 0)
    (F : C.Modules) [F.IsCoherent] (j : F ⟶ Stacks.Duality.dualizingSheafOverField f)
    [Mono j] (nj : j ≠ 0) : eulerCharacteristic k f F < 0 := by
  have seq : (ShortComplex.mk j (cokernel.π j) (cokernel.condition j)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance
  obtain ⟨_, inj, _, _, _⟩ := exists_cohomologyOverField_longExactSequence k f seq
  letI := Stacks.Duality.finiteDimensional_cohomologyOverField_zero_dualizingSheafOverField f hd
  have small : Module.finrank k (cohomologyOverField k f F 0) ≤ 0 :=
    (LinearMap.finrank_le_finrank_of_injective (f := (cohomologyOverFieldMap k f j 0).hom) inj).trans_eq
      ((Stacks.Duality.finrank_cohomologyOverField_zero_dualizingSheafOverField f hd).trans hgen)
  letI := finiteDimensional_cohomologyOverField_of_isProper k f F 1
  have pos : Module.finrank k (cohomologyOverField k f F 1) ≠ 0 := by
    intro zero
    letI := Module.finrank_zero_iff.mp zero
    let e := Stacks.Duality.homDualizingSheafAddEquiv f hd F (isQuasicoherent_of_isCoherent F)
    exact nj (e.injective ((ModuleCat.isZero_of_subsingleton (cohomologyOverField k f F 1)).eq_of_src
      (e j) (e 0)))
  rw [eulerCharacteristic_eq_sub_of_isZero k f F (isZero_cohomologyOverField_two_le k f hd F)]
  omega

private theorem genusZeroIdealTwistVanishing {k : Type u} [Field k] {C : Scheme.{u}}
    (f : C ⟶ Spec (.of k)) [IsProper f] (hd : topologicalKrullDim C ≤ 1)
    (constants : Module.finrank k (cohomologyOverField k f (SheafOfModules.unit C.ringCatSheaf) 0) = 1)
    (genusZero : genus f = 0) (L : C.Modules) [inv : Stacks.Ample.IsInvertibleModule C L]
    (ample : Scheme.Modules.IsAmple C L) (I : C.Modules) [hI : I.IsCoherent]
    (ι : I ⟶ SheafOfModules.unit C.ringCatSheaf) [Mono ι] (chiI : eulerCharacteristic k f I = -1) :
    IsZero (cohomologyOverField k f ((Scheme.Modules.tensorLeft L).obj I) 1) := by
  classical
  letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian f
  let W := Stacks.Duality.dualizingSheafOverField f
  let M := tensorPowModule C L (-1)
  let N : C.Modules := M ⊗ W
  let T := Scheme.Modules.tensorLeft L
  letI : M.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k f M
  letI : L.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k f L
  letI : N.IsQuasicoherent := @AlgebraicGeometry.tensorSheaf_isQuasicoherent C.toRingedSpace M W
    (isQuasicoherent_of_isCoherent M) (Stacks.Duality.isQuasicoherent_dualizingSheafOverField f)
  letI (B : C.Modules) [B.IsCoherent] : (T.obj B).IsCoherent := fixedCurve_tensor_coherent L B
  letI : T.IsEquivalence := (Stacks.SheafOfModules.isInvertible_iff_tensorLeftFunctor_isEquivalence _ _ L).mp
    ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 inv)
  let unit : L ⊗ M ≅ 𝟙_ C.Modules := whiskerRightIso (tensorPowModuleOneIso C L).symm M ≪≫
    tensorPowModuleAddIso C L 1 (-1) ≪≫ tensorPowModuleZeroIso C L
  let cancel : T.obj N ≅ W := (α_ L M W).symm ≪≫ whiskerRightIso unit W ≪≫ λ_ W
  by_contra nonzero
  obtain ⟨g, hg⟩ := Stacks.Duality.exists_ne_zero_hom_dualizingSheaf f hd (T.obj I)
    (isQuasicoherent_of_isCoherent _) nonzero
  let φ : I ⟶ N := T.preimage (g ≫ cancel.inv)
  have hφ : φ ≠ 0 := by
    intro h
    apply hg
    apply (cancel_mono cancel.inv).mp
    rw [← T.map_preimage (g ≫ cancel.inv), show T.preimage (g ≫ cancel.inv) = 0 from h, T.map_zero, zero_comp]
  suffices obstruct : ∀ ψ : I ⟶ N, ψ ≠ 0 → False by exact obstruct φ hφ
  intro φ hφ
  let K := kernel φ
  let A := Abelian.coimage φ
  let b : A ⟶ N := Abelian.factorThruCoimage φ
  letI : Mono b := inferInstanceAs (Mono (Abelian.factorThruCoimage φ))
  letI : I.IsQuasicoherent := isQuasicoherent_of_isCoherent I
  letI : K.IsQuasicoherent := Stacks.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel φ
  letI : K.IsCoherent := Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_of_mono_of_isQuasicoherent
    hI (kernel.ι φ)
  letI : A.IsCoherent := Stacks.AlgebraicGeometry.ProperMapping.isCoherent_cokernel_modules
    (inferInstanceAs K.IsCoherent) hI (kernel.ι φ)
  let jK : K ⟶ SheafOfModules.unit C.ringCatSheaf := kernel.ι φ ≫ ι
  letI : Mono jK := mono_comp _ _
  have properK : ¬ IsIso jK := by
    intro full
    letI : IsIso (kernel.ι φ ≫ ι) := full
    letI : Epi ι := epi_of_epi (kernel.ι φ) ι
    letI : IsIso ι := isIso_of_mono_of_epi ι
    letI : IsIso (kernel.ι φ) := IsIso.of_isIso_comp_right (kernel.ι φ) ι
    exact hφ ((cancel_epi (kernel.ι φ)).mp (by simp))
  have kerRank := fixedCurve_properSubsheaf_noSections f constants jK properK
  have kerLe := eulerCharacteristic_le_finrank_cohomologyOverField_zero k f K (isZero_cohomologyOverField_two_le k f hd K)
  let j : T.obj A ⟶ W := T.map b ≫ cancel.hom
  letI : Mono j := mono_comp _ _
  have nj : j ≠ 0 := by
    intro eq
    have eqb : T.map b = 0 := (cancel_mono cancel.hom).mp (by simpa only [j, zero_comp] using eq)
    have bz : b = 0 := T.map_injective (eqb.trans (T.map_zero _ _).symm)
    exact hφ (by rw [← Abelian.coimage.fac φ, show Abelian.factorThruCoimage φ = 0 from bz, comp_zero])
  have neg := negativeEulerOfDualizingSubsheaf f hd genusZero (T.obj A) j nj
  have less := fixedCurve_euler_lt_of_negative_ampleTwist f hd L ample (F := A) neg
  let seqI := ShortComplex.mk (kernel.ι φ) (Abelian.coimage.π φ) (cokernel.condition _)
  have shortI : seqI.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance
  have add := eulerCharacteristic_add_of_shortExact k f shortI
  change eulerCharacteristic k f I = eulerCharacteristic k f K + eulerCharacteristic k f A at add
  change eulerCharacteristic k f A < eulerCharacteristic k f (T.obj A) at less
  omega

/-- On a proper curve of genus zero with scalar constants, an ample line bundle separates
length two, even for a nonreduced curve. For an ideal of colength two, a nonzero map
from its twist to the dualizing sheaf would give a quotient of Euler characteristic at
most −2 before twisting. Its kernel has no global sections. -/
private theorem genusZeroSeparates {k : Type u} [Field k] {C : Scheme.{u}}
    (f : C ⟶ Spec (.of k)) [IsProper f] (hd : topologicalKrullDim C = 1)
    (constants : Module.finrank k (cohomologyOverField k f (SheafOfModules.unit C.ringCatSheaf) 0) = 1)
    (genusZero : genus f = 0) (L : C.Modules) [inv : Stacks.Ample.IsInvertibleModule C L]
    (ample : Scheme.Modules.IsAmple C L) : SurjectsOnDegreeTwo f L := by
  classical
  letI := fixedConstants_iso f constants
  let S : CohenMacaulayCurveSituation := { k := k, X := C, f := f, dimension_one := hd }
  apply S.surjectsOnDegreeTwo_of_forall_isZero_cohomology_idealTwist L
  intro Z hz _ len
  let I := S.idealSheafModule Z
  letI : I.IsCoherent := S.isCoherent_idealSheafModule Z
  let ι := Stacks.IdealSheafSequence.divisorIdealMap Z
  letI : Mono ι := inferInstanceAs (Mono (kernel.ι (Stacks.IdealSheafSequence.divisorQuotientMap Z)))
  have chi := S.eulerCharacteristic_idealSheafModule Z hz
  change genus S.f = 0 at genusZero
  rw [genusZero, len] at chi
  have chiI : eulerCharacteristic k f I = -1 := chi.trans (by decide)
  exact genusZeroIdealTwistVanishing f hd.le constants genusZero L ample I ι chiI

end Curve

private noncomputable abbrev cutChi {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [IsProper p] (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    (n : ℤ) : ℤ := @eulerCharacteristic k _ Y p _ (tensorPowModule Y L n)
      (AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k p _)

private noncomputable def powerSucc {Y : Scheme.{u}} (L : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Y L] (n : ℤ) :
    tensorPowModule Y L (n-1) ⊗ L ≅ tensorPowModule Y L n :=
  whiskerLeftIso _ (tensorPowModuleOneIso Y L).symm ≪≫ tensorPowModuleAddIso Y L (n-1) 1 ≪≫
    eqToIso (congrArg (tensorPowModule Y L) (sub_add_cancel n 1))

private theorem cutPowerEuler {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [IsProper p] (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    (t : L.sections) (reg : IsRegularSection Y.sheaf.obj Y.ringCatSheaf.property t) (n : ℤ) :
    let D := zeroScheme Y L (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj L
    letI := isInvertible_pullbackObj i L
    cutChi (i ≫ p) G n = cutChi p L n - cutChi p L (n-1) := by
  intro D i G
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i L
  let A := tensorPowModule Y L (n-1)
  let B := tensorPowModule Y L n
  let C := tensorPowModule D.subscheme G n
  let e : A ⊗ L ≅ B := powerSucc L n
  let b := Stacks.AlgebraicGeometry.HyperplaneTwistSequence.pullbackTensorPowModuleIntIso i L n
  letI : IsProper (i ≫ p) := inferInstanceAs (IsProper (D.subschemeι ≫ p))
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  letI : A.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k p _
  letI : B.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k p _
  letI : C.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k (i ≫ p) _
  letI : Stacks.Ample.IsInvertibleModule D.subscheme ((Scheme.Modules.pullback i).obj B) :=
    isInvertible_pullbackObj i B
  letI : ((Scheme.Modules.pullback i).obj B).IsCoherent :=
    AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k (i ≫ p) _
  exact (eulerCharacteristic_eq_of_iso k (i ≫ p) b).symm.trans
    (quadrics_regularCut_euler p L t reg D rfl A B e)

section Recognition

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
  (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
  (hd : topologicalKrullDim X = 3) (H : X.Modules) [invH : Stacks.Ample.IsInvertibleModule X H]
  (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
  [Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s))]
  (ample : Scheme.Modules.IsAmple X H)
  (root : Nonempty (sheafDual (canonicalBundle s) ≅ schemeTensorPower X H hH 3))
  (gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H hH)))

include hd hH ample root in
private theorem regularPairSeparation (t : H.sections)
    (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property t) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj H
    letI := isInvertible_pullbackObj i H
    ∀ z : G.sections, IsRegularSection D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.2 z →
      let C := zeroScheme D.subscheme G (z.eval (op ⊤))
      let j := C.subschemeι
      Function.Surjective (pullbackGlobalSections i H) ∧ Function.Surjective (pullbackGlobalSections j G) ∧
      SurjectsOnDegreeTwo (j ≫ i ≫ s) ((Scheme.Modules.pullback j).obj G) := by
  intro D i G
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  intro z hz C j
  let p := i ≫ s
  let q := j ≫ p
  let N := (Scheme.Modules.pullback j).obj G
  let O := SheafOfModules.unit C.subscheme.ringCatSheaf
  letI : Stacks.Ample.IsInvertibleModule C.subscheme N := isInvertible_pullbackObj j G
  letI : IsProper p := inferInstanceAs (IsProper (D.subschemeι ≫ s))
  letI : IsProper q := inferInstanceAs (IsProper (C.subschemeι ≫ p))
  letI : LocallyOfFiniteType q := (inferInstance : IsProper q).toLocallyOfFiniteType
  letI : Stacks.Divisors.IsEffectiveCartierDivisor D := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).2 reg
  letI : Stacks.Divisors.IsEffectiveCartierDivisor C := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection D.subscheme G z).2 hz
  have dimD := topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k s (𝟙 X) 2 hd.le D
  have dimC := topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k p (𝟙 D.subscheme) 1 dimD C
  have vX := indexThreeVanishing s hd H hH ample root
  have vD (n : ℤ) (hn : -1 ≤ n) (a : ℕ) (ha : 0 < a) :=
    DegreeOneResume.regularPowerCutCohomologyZero s H t reg n a (vX n (by omega) a ha)
      (vX (n-1) (by omega) (a+1) (by omega))
  refine ⟨DegreeOneResume.restrictionSurjectiveOfIso i (tensorPowModuleOneIso X H)
    (DegreeOneResume.regularPowerRestrictionSurjective s H t reg 1 (vX 0 (by decide) 1 (by decide))),
    DegreeOneResume.restrictionSurjectiveOfIso j (tensorPowModuleOneIso D.subscheme G)
    (DegreeOneResume.regularPowerRestrictionSurjective p G z hz 1 (vD 0 (by decide) 1 (by decide))), ?_⟩
  letI (n : ℤ) : (tensorPowModule X H n).IsCoherent := SheafOfModules.isCoherent_of_isInvertible k s _
  obtain ⟨one, roots⟩ := eulerValuesOfAnticanonicalRoot s hd H hH ample 3 (by decide) root
  have x₀ : cutChi s H 0 = 1 := one
  have x₁ : cutChi s H (-1) = 0 := roots 1 (by decide) (by decide)
  have x₂ : cutChi s H (-2) = 0 := roots 2 (by decide) (by decide)
  have x₃ : cutChi s H (-3) = -1 := indexThreeEulerCanonical s hd H hH ample root
  have χ (n : ℤ) : cutChi q N n = (cutChi s H n - cutChi s H (n-1)) -
      (cutChi s H (n-1) - cutChi s H (n-1-1)) := by
    rw [cutPowerEuler p G z hz n, cutPowerEuler s H t reg n, cutPowerEuler s H t reg (n-1)]
  have χ₀ : cutChi q N 0 = 1 := by
    rw [χ 0]
    change cutChi s H 0 - cutChi s H (-1) - (cutChi s H (-1) - cutChi s H (-2)) = 1
    rw [x₀, x₁, x₂] <;> decide
  have χ₁ : cutChi q N (-1) = -1 := by
    rw [χ (-1)]
    change cutChi s H (-1) - cutChi s H (-2) - (cutChi s H (-2) - cutChi s H (-3)) = -1
    rw [x₁, x₂, x₃] <;> decide
  let M := tensorPowModule C.subscheme N (-1)
  letI : M.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k q M
  have dim : topologicalKrullDim C.subscheme = 1 := by
    apply le_antisymm dimC
    by_contra! small
    have eqn := recognitionEulerSingle q M 0 fun a ha => ModuleCat.subsingleton_of_isZero
      (isZero_cohomologyOverField_of_topologicalKrullDim_le' k q M (d := 0) (dim_le_zero_of_lt_one small) (Nat.pos_of_ne_zero ha))
    change eulerCharacteristic k q M = -1 at χ₁
    simp only [pow_zero, one_mul] at eqn
    omega
  letI : O.IsCoherent := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k q
  letI (n : ℤ) : (tensorPowModule C.subscheme N n).IsCoherent := SheafOfModules.isCoherent_of_isInvertible k q _
  have vC (a : ℕ) (ha : 0 < a) : Subsingleton (cohomologyOverField k q O a) :=
    (cohomologyOverFieldIso k q (tensorPowModuleZeroIso C.subscheme N) a).toLinearEquiv.toEquiv.subsingleton_congr.mp
      (DegreeOneResume.regularPowerCutCohomologyZero p G z hz 0 a (vD 0 (by decide) a ha) (vD (-1) (by decide) (a+1) (by omega)))
  have eqn := recognitionEulerSingle q O 0 fun a ha => vC a (Nat.pos_of_ne_zero ha)
  simp only [pow_zero, one_mul] at eqn
  have χO : eulerCharacteristic k q O = 1 := (eulerCharacteristic_eq_of_iso k q (tensorPowModuleZeroIso C.subscheme N)).symm.trans χ₀
  have constants : Module.finrank k (cohomologyOverField k q O 0) = 1 := by
    exact_mod_cast eqn.symm.trans χO
  letI := vC 1 (by decide)
  have genusZero : genus q = 0 := (structureSheafCohomologyIsoCohomologyOverField k q 1).toLinearEquiv.finrank_eq.trans
    (Module.finrank_zero_of_subsingleton (R := k) (M := cohomologyOverField k q O 1))
  exact genusZeroSeparates q dim constants genusZero N (Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion j G
    (Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion i H ample))

/-- A positive additive degree forbids a generator from being the sum of two
effective positive multiples. The degree of the generator is arbitrary. -/
private theorem primitive_no_positive_split {P : Type*} [AddCommGroup P]
    (h : P) (gen : Function.Bijective (zmultiplesHom P h)) (v : P →+ ℤ) {a b : P}
    (total : a + b = h) (ha : 0 < v a) (hb : 0 < v b) : False := by
  obtain ⟨i, hi⟩ := gen.2 a
  obtain ⟨j, hj⟩ := gen.2 b
  change i • h = a at hi
  change j • h = b at hj
  have pos : 0 < v h := by rw [← total, map_add]; omega
  have mult (t : ℤ) : v (t • h) = t * v h := by rw [map_zsmul, zsmul_eq_mul, Int.cast_id]
  have pi : 0 < i := pos_of_mul_pos_left (by rw [← mult, hi]; exact ha) pos.le
  have pj : 0 < j := pos_of_mul_pos_left (by rw [← mult, hj]; exact hb) pos.le
  have sum : i + j = (1 : ℤ) := gen.1 (by
    change (i + j) • h = (1 : ℤ) • h
    rw [add_zsmul, hi, hj, total, one_zsmul])
  omega

include hd hH ample root gen in
private theorem primitive_fixedPart_eq_top (B : X.IdealSheafData) [effB : Stacks.Divisors.IsEffectiveCartierDivisor B]
    (M : X.Modules) [invM : Stacks.Ample.IsInvertibleModule X M]
    (e : M ⊗ Stacks.Divisors.divisorSheaf B ≅ H) (f : M ⟶ H)
    (onto : Function.Surjective (f.app ⊤)) : B = ⊤ := by
  classical
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : M.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s M
  letI := recognitionSectionsFinite s M
  let f₀ : globalSectionsOverField k s M →ₗ[k] globalSectionsOverField k s H :=
    ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ ⊤ (by simp)).hom).map
      ((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).map f)).hom
  have rankH := (indexThreeNumerics s hd H hH ample root).2
  have rankM : 2 ≤ Module.finrank k (globalSectionsOverField k s M) := by
    have le := LinearMap.finrank_le_finrank_of_surjective (f := f₀) onto
    omega
  letI : Nontrivial (globalSectionsOverField k s M) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨a, ha⟩ := exists_ne (0 : globalSectionsOverField k s M)
  let A := zeroScheme X M (a : Γ(M, ⊤))
  let t := Stacks.SheafOfModules.sectionsOfTop M (a : Γ(M, ⊤))
  have value : t.eval (op ⊤) = a := Stacks.SheafOfModules.sectionsOfTop_eval_top M _
  have regular := isRegularSection_of_eval_top_ne_zero M t (value.trans_ne ha)
  letI : Stacks.Divisors.IsEffectiveCartierDivisor A := by
    have eff := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X M t).2 regular
    rwa [value] at eff
  let line : M ≅ Stacks.Divisors.divisorSheaf A := invertibleSheafIsoZeroSchemeOfIsRegularSection M t regular ≪≫
    eqToIso (congrArg (fun z : Γ(M, ⊤) => Stacks.Divisors.divisorSheaf (zeroScheme X M z)) value)
  let h := X.picardClass H invH
  let m := X.picardClass M invM
  let b := Stacks.Divisors.picardClass B
  let p := picardIntersection k s (𝟙 X) 3 hd.le
  let φ : X.picardGroup →+ ℤ := (p.toLinearMap (fun _ => h) 0).toAddMonoidHom
  have eval (v : X.picardGroup) : φ v = p ![v,h,h] := by
    change p (Function.update (fun _ => h) 0 v) = _
    congr 1
    funext i
    fin_cases i <;> simp [Function.update]
  have split : b + m = h := by
    rw [add_comm]
    exact (Stacks.SheafOfModules.picardClass_schemeTensor X M (Stacks.Divisors.divisorSheaf B) invM _).symm.trans
      ((X.picardClass_eq_iff _ _ _ _).2 ⟨e⟩)
  have classA : Stacks.Divisors.picardClass A = m := (X.picardClass_eq_iff _ _ _ _).2 ⟨line.symm⟩
  have pm : 0 < φ m := by
    rw [eval, ← classA]
    exact fixedDivisor_ampleSquare_positive s hd H ample A (fixedRestrictedZero_nonempty_of_rank s M rankM a ha)
  by_contra nonempty
  have supp : (B.support : Set X).Nonempty := Set.nonempty_iff_ne_empty.mpr fun hb =>
    nonempty ((Scheme.IdealSheafData.support_eq_bot_iff B).mp (SetLike.coe_injective hb))
  have pb : 0 < φ b := (eval b).symm ▸ fixedDivisor_ampleSquare_positive s hd H ample B supp
  exact primitive_no_positive_split h gen φ split pb pm

include hd hH ample root gen in
/-- Some global polarization section restricts nontrivially to each integral surface. -/
theorem primitivePolarization_noFixedDivisor (P : X.IdealSheafData) (prime : IsIntegral P.subscheme)
    (dim : topologicalKrullDim P.subscheme = 2) :
    ∃ t : Γ(H, ⊤), pullbackGlobalSections P.subschemeι H t ≠ 0 := by
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian X := ⟨⟩
  letI : IsIntegral P.subscheme := prime
  have rank := (indexThreeNumerics s hd H hH ample root).2
  letI : Nontrivial (globalSectionsOverField k s H) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨w,hw⟩ := exists_ne (0 : globalSectionsOverField k s H)
  let t := Stacks.SheafOfModules.sectionsOfTop H (w : Γ(H, ⊤))
  obtain ⟨B,eff,M,inv,e,bij,product,moves⟩ := exists_fixedResidualSystem (isRegular_of_smooth_over_field s) H t
    ((Stacks.SheafOfModules.sectionsOfTop_eval_top H _).trans_ne hw)
  letI := eff
  letI := inv
  let f := fixedResidualMultiply M B ≫ e.hom
  have free := fixedResidual_detects_surfaces s hd M moves
  have empty := primitive_fixedPart_eq_top s hd H hH ample root gen B M e f bij.2
  obtain ⟨a, ha⟩ := free P prime dim
  have avoids := fixedPrime_nonvanishing P M a ha
  let y := P.subschemeι (genericPoint P.subscheme)
  have na : a ≠ 0 := by
    intro eq
    rw [Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff, eq, map_zero] at avoids
    exact avoids (Submodule.zero_mem _)
  refine ⟨f.app ⊤ a, fixedRestriction_ne_zero_of_generic P H _ ?_⟩
  apply (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme H _ y).2
  change y ∉ (zeroScheme X H (f.app ⊤ a)).support
  rw [product a na, empty, Scheme.IdealSheafData.top_mul]
  exact (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme M a y).1 avoids

include hd hH ample root gen in
/-- The actual complete system generates every stalk of the polarization. -/
private theorem indexThreeGeneration : Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(H, ⊤) → Γ(H, ⊤)) := by
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  have rank := (indexThreeNumerics s hd H hH ample root).2
  letI : Nontrivial (globalSectionsOverField k s H) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨a,ha⟩ := exists_ne (0 : globalSectionsOverField k s H)
  let t := Stacks.SheafOfModules.sectionsOfTop H (a : Γ(H, ⊤))
  have reg := isRegularSection_of_eval_top_ne_zero H t ((Stacks.SheafOfModules.sectionsOfTop_eval_top H _).trans_ne ha)
  let D := zeroScheme X H (t.eval (op ⊤))
  let G := (Scheme.Modules.pullback D.subschemeι).obj H
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj D.subschemeι H
  have eD := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).2 reg
  obtain ⟨b, _, rz⟩ := fixedCartier_regularSection s hd H ⟨a,ha⟩
    (primitivePolarization_noFixedDivisor s hd H hH ample root gen) D eD
  let z := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections D.subschemeι H b)
  let C := zeroScheme D.subscheme G (z.eval (op ⊤))
  let N := (Scheme.Modules.pullback C.subschemeι).obj G
  letI : Stacks.Ample.IsInvertibleModule C.subscheme N := isInvertible_pullbackObj C.subschemeι G
  obtain ⟨first, second, sep⟩ := regularPairSeparation s hd H hH ample root t reg z rz
  exact recognitionGenerates_of_member H _ first
    (recognitionGenerates_of_member G _ second
      (generatesStalks_id_of_surjectsOnDegreeTwo (C.subschemeι ≫ D.subschemeι ≫ s) N sep))

include hd hH ample root gen in
/-- All degree-two test schemes, including tangent directions, are separated
on the original polarized threefold. -/
private theorem indexThreeSeparation : SurjectsOnDegreeTwo s H := by
  intro Z r hr degree
  letI := hr
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  by_contra fail
  let f := recognitionRestriction s H r
  let V := LinearMap.ker f
  let G₀ := (Scheme.Modules.pullback r).obj H
  letI : Stacks.Ample.IsInvertibleModule Z G₀ := isInvertible_pullbackObj r H
  have source := (indexThreeNumerics s hd H hH ample root).2
  have target := recognitionPairSectionRank (r ≫ s) G₀ degree
  letI : Module.Finite k (globalSectionsOverField k s H) := Module.finite_of_finrank_pos (R := k) (by omega)
  letI : Module.Finite k (globalSectionsOverField k (r ≫ s) G₀) :=
    Module.finite_of_finrank_pos (R := k) (by omega)
  have total := f.finrank_range_add_finrank_ker
  have bound := Submodule.finrank_le (LinearMap.range f)
  have targetRank : Module.finrank k (globalSectionsOverField k (r ≫ s)
      ((Scheme.Modules.pullback r).obj H)) = 2 := target
  have upper : Module.finrank k (LinearMap.range f) ≤ 2 := bound.trans_eq targetRank
  have large : 0 < Module.finrank k V := by change 0 < Module.finrank k (LinearMap.ker f); omega
  letI : Nontrivial V := Module.nontrivial_of_finrank_pos large
  obtain ⟨a,ha⟩ := exists_ne (0 : V)
  have an : a.1 ≠ 0 := fun eq => ha (Subtype.ext eq)
  let t := Stacks.SheafOfModules.sectionsOfTop H (a.1 : Γ(H, ⊤))
  have ht : t.eval (op ⊤) = a.1 := Stacks.SheafOfModules.sectionsOfTop_eval_top H _
  have reg := isRegularSection_of_eval_top_ne_zero H t (ht.trans_ne an)
  let D := zeroScheme X H (t.eval (op ⊤))
  let G := (Scheme.Modules.pullback D.subschemeι).obj H
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj D.subschemeι H
  have eD := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).2 reg
  have gen := indexThreeGeneration s hd H hH ample root gen
  obtain ⟨b,hb,rz⟩ := fixedSubsystem_regularSection s hd H V
    (fun P prime dim => @fixedTest_kernelMoves k _ X Z s _ r hr degree H _ ample gen fail P prime dim) D eD
  let z := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections D.subschemeι H b)
  obtain ⟨first, second, sep⟩ := regularPairSeparation s hd H hH ample root t reg z rz
  exact fail (fixedTestFactor_of_pair s H r degree (t.eval (op ⊤)) b (by rw [ht]; exact a.2) hb z
    (Stacks.SheafOfModules.sectionsOfTop_eval_top G _) sep first second)

end Recognition

attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

private theorem equation_inverseCube_euler {k : Type u} [Field k] {d : ℕ} (F : polyGrading k 4 d)
    (hF : (F : MvPolynomial (Fin 5) k) ≠ 0) :
    embeddedTwistEuler (fourSpaceEquationIdeal F).subschemeι (-3) = -((d + 2).choose 4 : ℤ) := by
  rw [equationTwistEuler_sub F hF, show (-3 : ℤ) - d = -(((d + 1) + 2 : ℕ) : ℤ) by push_cast; ring,
    fourSpace_inverseTwist_euler k (d + 1)]
  have hzero := fourSpace_inverseTwist_euler k 1
  norm_num at hzero
  rw [hzero, show Nat.choose 2 4 = 0 by decide, Nat.cast_zero, zero_sub]

theorem primitiveIndexThreeRecognition_proved : PrimitiveIndexThreeRecognitionStatement.{u} := by
  intro k _ _ _ X s _ _ hd H _ hH _ _ _ ample gen root
  obtain ⟨_, count⟩ := indexThreeNumerics s hd H hH ample root
  obtain ⟨j, hj, tri, ⟨pol⟩⟩ := recognitionEmbedding_of_degreeTwo s H count
    (indexThreeSeparation s hd H hH ample root gen)
  subst s
  let s := j ≫ projToSpecCoeff k 4
  letI : IsIntegral X := (inferInstance : IsProjectiveVariety k s).toIsVariety.toIsIntegral
  letI := embeddedTwist_coherent j (-3)
  letI := SheafOfModules.isCoherent_of_isInvertible k s (tensorPowModule X H (-3))
  have hχ : embeddedTwistEuler j (-3) = -1 :=
    (eulerCharacteristic_eq_of_iso k s (restrictedTwistIsoPolarizationPower j H pol (-3))).trans
      (indexThreeEulerCanonical s hd H hH ample root)
  obtain ⟨d, F, hF, hJ⟩ := exists_equation_of_embedded_threefold j hd
  let J := fourSpaceEquationIdeal F
  have hker : j.ker = J := hJ
  let g := IsClosedImmersion.lift J.subschemeι j (by rw [Scheme.IdealSheafData.ker_subschemeι, hker])
  letI : IsIso g := IsClosedImmersion.isIso_lift _ _ (by rw [Scheme.IdealSheafData.ker_subschemeι, hker])
  have triangle : g ≫ J.subschemeι = j := IsClosedImmersion.lift_fac _ _ _
  have hvalue := (embeddedTwistEuler_eq_of_overIso (asIso g) J.subschemeι j triangle (-3)).trans
    (equation_inverseCube_euler F hF)
  rw [hχ] at hvalue
  have choose : (d + 2).choose 4 = 1 := by omega
  have cases := Nat.choose_eq_one_iff.mp choose
  have deg : d = 2 := by omega
  subst d
  exact ⟨j, hj, rfl, ⟨pol⟩, F, hF, hJ⟩

end FanoThreefolds.PanelG
