import FanoThreefolds.PanelEAnticanonical
import FanoThreefolds.DegreeOneSectionRingDimensions
import FanoThreefolds.PanelBSectionHilbertSeries
import FanoThreefolds.IntrinsicGeneration
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.DualizingDegree
import StacksFrontier.AlgebraicGeometry.Divisors.GorensteinEffectiveCartier
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SectionDegree
import FanoThreefolds.DoubleSolidGenerationCurve
import StacksFrontier.AlgebraicGeometry.Curves.LinearSeries
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingDimensionDualityBundle
import StacksFrontier.AlgebraicGeometry.Picard.ClosedPointDegreeOne
import FanoThreefolds.IntrinsicFixedDivisors
import StacksFrontier.AlgebraicGeometry.Curves.GenusOne.PointDivisor

section

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.Ample (tensorPowModule tensorPowModuleZeroIso tensorPowModuleOneIso)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible

noncomputable abbrev linePowerEuler {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (n : ℤ) : ℤ := @eulerCharacteristic k _ X s _ (tensorPowModule X H n)
      (AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s _)

/-- The Euler sequence for a regular Cartier section on a proper scheme, expressed using
integer powers of the restricted polarization. -/
theorem linePowerEuler_regularCut {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (t : H.sections) (reg : IsRegularSection _ _ t) (n : ℤ) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj H
    letI := isInvertible_pullbackObj i H
    linePowerEuler (i ≫ s) G n = linePowerEuler s H n - linePowerEuler s H (n-1) := by
  intro D i G
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  let A := tensorPowModule X H (n-1)
  let B := tensorPowModule X H n
  let C := tensorPowModule D.subscheme G n
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI hA : A.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k s A
  letI hB : B.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k s B
  letI hC : C.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k (i ≫ s) C
  obtain ⟨f,g,w,seq⟩ := DegreeOneResume.regularPowerCutSequence H t reg n
  letI hP : ((Scheme.Modules.pushforward i).obj C).IsCoherent :=
    Stacks.AlgebraicGeometry.ProperMapping.isCoherent_X₃_of_shortExact_modules seq hA hB
  have add : eulerCharacteristic k s B = eulerCharacteristic k s A +
      eulerCharacteristic k s ((Scheme.Modules.pushforward i).obj C) := eulerCharacteristic_add_of_shortExact k s seq
  have hp := eulerCharacteristic_pushforward_of_isClosedImmersion k i s C hC hP
  change eulerCharacteristic k (i ≫ s) C = eulerCharacteristic k s B - eulerCharacteristic k s A
  omega

theorem anticanonicalPolarizedEulerFour {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X H) :
    let h : ℤ := Module.finrank k (globalSectionsOverField k s H)
    linePowerEuler s H 0 = 1 ∧ linePowerEuler s H 1 = h ∧
      linePowerEuler s H (-1) = -1 ∧ linePowerEuler s H (-2) = -h := by
  intro h
  let P := tensorPowModule X H
  letI (n : ℤ) : (P n).IsCoherent := SheafOfModules.isCoherent_of_isInvertible k s (P n)
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  have rank0 : Module.finrank k (cohomologyOverField k s (P 0) 0) = 1 :=
    (finrank_cohomologyOverField_eq_of_iso k s (tensorPowModuleZeroIso X H) 0).trans (recognitionConstantRank s)
  have rank1 : (Module.finrank k (cohomologyOverField k s (P 1) 0) : ℤ) = h := by
    exact congrArg (fun n : ℕ => (n : ℤ))
      ((finrank_cohomologyOverField_eq_of_iso k s (tensorPowModuleOneIso X H) 0).trans
        (finrank_globalSectionsOverField k s H).symm)
  have pos (n : ℕ) (hn : 0 < n) := Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H n hn
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).1 ample)
  have χplus (n : ℕ) : linePowerEuler s H (n : ℤ) = (Module.finrank k (cohomologyOverField k s (P (n : ℤ)) 0) : ℤ) := by
    simpa only [pow_zero, one_mul] using recognitionEulerSingle s (P (n : ℤ)) 0
      (fun q hq => anticanonicalPowerHigherVanishing s hd H anti ample n q (Nat.pos_of_ne_zero hq))
  refine ⟨(χplus 0).trans (by exact_mod_cast rank0), (χplus 1).trans rank1, ?_, ?_⟩
  · have e := recognitionEulerNegativeDual s hd (P 1) (pos 1 (by decide)) (recognitionInversePowerIsoDual H 1).some
      ((anticanonicalPowerCanonicalShift s hd H anti 1).some ≪≫ tensorPowModuleZeroIso X H)
    simpa only [recognitionConstantRank s, Nat.cast_one] using e
  · exact (recognitionEulerNegativeDual s hd (P 2) (pos 2 (by decide)) (recognitionInversePowerIsoDual H 2).some
      (anticanonicalPowerCanonicalShift s hd H anti 2).some).trans (congrArg Neg.neg rank1)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual Euler characteristics of the structure sheaf and its polarization on
any regular two-section anticanonical intersection, including a nonreduced curve. -/
theorem anticanonicalSectionCurveEuler {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X H)
    (t : H.sections) (reg : IsRegularSection _ _ t) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj H
    letI := isInvertible_pullbackObj i H
    ∀ (z : G.sections), IsRegularSection _ _ z →
      let C := zeroScheme D.subscheme G (z.eval (op ⊤))
      let j := C.subschemeι
      let q := j ≫ i ≫ s
      let L := (Scheme.Modules.pullback j).obj G
      letI := isInvertible_pullbackObj j G
      letI := SheafOfModules.isCoherent_of_isInvertible k q L
      letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k q
      let h : ℤ := Module.finrank k (globalSectionsOverField k s H)
      eulerCharacteristic k q (SheafOfModules.unit C.subscheme.ringCatSheaf) = 3-h ∧
      eulerCharacteristic k q L = h-3 := by
  intro D i G
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  intro z hz C j q L
  letI : Stacks.Ample.IsInvertibleModule C.subscheme L := isInvertible_pullbackObj j G
  let p := i ≫ s
  letI : IsProper p := inferInstanceAs (IsProper (D.subschemeι ≫ s))
  letI : IsProper q := inferInstanceAs (IsProper (C.subschemeι ≫ p))
  letI := SheafOfModules.isCoherent_of_isInvertible k q L
  letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k q
  letI (n : ℤ) : (tensorPowModule C.subscheme L n).IsCoherent := SheafOfModules.isCoherent_of_isInvertible k q _
  let h : ℤ := Module.finrank k (globalSectionsOverField k s H)
  obtain ⟨x₀,x₁,xm₁,xm₂⟩ := anticanonicalPolarizedEulerFour s hd H anti ample
  have diff (n : ℤ) : linePowerEuler q L n = (linePowerEuler s H n - linePowerEuler s H (n-1)) -
      (linePowerEuler s H (n-1) - linePowerEuler s H (n-1-1)) := by
    rw [linePowerEuler_regularCut p G z hz n, linePowerEuler_regularCut s H t reg n, linePowerEuler_regularCut s H t reg (n-1)]
  have zero : linePowerEuler q L 0 = 3-h := by
    have e := diff 0
    change linePowerEuler q L 0 = (linePowerEuler s H 0 - linePowerEuler s H (-1)) -
      (linePowerEuler s H (-1) - linePowerEuler s H (-2)) at e
    rw [x₀,xm₁,xm₂] at e
    change linePowerEuler q L 0 = 3-(Module.finrank k (globalSectionsOverField k s H) : ℤ)
    omega
  have one : linePowerEuler q L 1 = h-3 := by
    have e := diff 1
    change linePowerEuler q L 1 = (linePowerEuler s H 1 - linePowerEuler s H 0) -
      (linePowerEuler s H 0 - linePowerEuler s H (-1)) at e
    rw [x₁,x₀,xm₁] at e
    change linePowerEuler q L 1 = (Module.finrank k (globalSectionsOverField k s H) : ℤ)-3
    omega
  exact ⟨(eulerCharacteristic_eq_of_iso k q (tensorPowModuleZeroIso C.subscheme L)).symm.trans zero,
    (eulerCharacteristic_eq_of_iso k q (tensorPowModuleOneIso C.subscheme L)).symm.trans one⟩

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.Ample (tensorPowModule tensorPowModuleZeroIso tensorPowModuleOneIso)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible

private theorem zeroRank {k : Type u} [Field k] {M : ModuleCat.{u} k} (v : Subsingleton M) :
    Module.finrank k M = 0 := by
  letI := v
  exact Module.finrank_zero_of_subsingleton

private noncomputable abbrev hPower {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] (n : ℤ) :=
  Module.finrank k (cohomologyOverField k s (tensorPowModule X H n) 0)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- For any two regular anticanonical cuts their scheme-theoretic curve has scalar
functions, and the restricted polarization has exactly two fewer sections than the ambient one. -/
theorem anticanonicalSectionCurveRanks {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X H)
    (t : H.sections) (reg : IsRegularSection _ _ t) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj H
    letI := isInvertible_pullbackObj i H
    ∀ (z : G.sections), IsRegularSection _ _ z →
      let C := zeroScheme D.subscheme G (z.eval (op ⊤))
      let j := C.subschemeι
      let q := j ≫ i ≫ s
      let L := (Scheme.Modules.pullback j).obj G
      Module.finrank k (cohomologyOverField k q (SheafOfModules.unit C.subscheme.ringCatSheaf) 0) = 1 ∧
      Module.finrank k (cohomologyOverField k q L 0) + 2 = Module.finrank k (globalSectionsOverField k s H) := by
  intro D i G
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  intro z hz C j q L
  let p := i ≫ s
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : IsProper p := inferInstanceAs (IsProper (D.subschemeι ≫ s))
  letI : IsProper q := inferInstanceAs (IsProper (C.subschemeι ≫ p))
  letI : Stacks.Ample.IsInvertibleModule C.subscheme L := isInvertible_pullbackObj j G
  have van := anticanonicalIntermediateCohomology s hd H anti ample
  have first (n : ℤ) : hPower s H n = hPower s H (n-1) + hPower p G n :=
    DegreeOneResume.regularPowerSectionDimension s H t reg n (van (n-1) 1 (by decide) (by decide))
  have second (n : ℤ) : hPower p G n = hPower p G (n-1) + hPower q L n :=
    DegreeOneResume.regularPowerSectionDimension p G z hz n
      (DegreeOneResume.regularPowerCutCohomologyZero s H t reg (n-1) 1
        (van (n-1) 1 (by decide) (by decide)) (van (n-1-1) 2 (by decide) (by decide)))
  have neg : Subsingleton (cohomologyOverField k s (tensorPowModule X H (-1)) 0) :=
    PanelB.negativeTwistCohomology s hd H ample (-1) (by decide) 0 (by decide)
  have xneg : hPower s H (-1) = 0 := zeroRank neg
  have dneg : hPower p G (-1) = 0 := zeroRank
    (DegreeOneResume.regularPowerCutCohomologyZero s H t reg (-1) 0 neg
      (van (-1-1) 1 (by decide) (by decide)))
  have xzero : hPower s H 0 = 1 := (finrank_cohomologyOverField_eq_of_iso k s (tensorPowModuleZeroIso X H) 0).trans (recognitionConstantRank s)
  have xone : hPower s H 1 = Module.finrank k (globalSectionsOverField k s H) :=
    (finrank_cohomologyOverField_eq_of_iso k s (tensorPowModuleOneIso X H) 0).trans (finrank_globalSectionsOverField k s H).symm
  have f₀ : hPower s H 0 = hPower s H (-1) + hPower p G 0 := first 0
  have f₁ : hPower s H 1 = hPower s H 0 + hPower p G 1 := first 1
  have g₀ : hPower p G 0 = hPower p G (-1) + hPower q L 0 := second 0
  have g₁ : hPower p G 1 = hPower p G 0 + hPower q L 1 := second 1
  have c₀ : hPower q L 0 = 1 := by omega
  have c₁ : hPower q L 1 + 2 = Module.finrank k (globalSectionsOverField k s H) := by omega
  exact ⟨(finrank_cohomologyOverField_eq_of_iso k q (tensorPowModuleZeroIso C.subscheme L) 0).symm.trans c₀,
    (congrArg (· + 2) (finrank_cohomologyOverField_eq_of_iso k q (tensorPowModuleOneIso C.subscheme L) 0).symm).trans c₁⟩

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The curve cut by any regular anticanonical pair has genus h⁰(A)−2 and polarization of
degree 2g−2 with h⁰=g and h¹=1. This uses its actual cohomology and applies to singular and
nonreduced cuts of dimension one. -/
theorem anticanonicalSectionCurveNumerics {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X H)
    (t : H.sections) (reg : IsRegularSection _ _ t) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj H
    letI := isInvertible_pullbackObj i H
    ∀ (z : G.sections), IsRegularSection _ _ z →
      let C := zeroScheme D.subscheme G (z.eval (op ⊤))
      let j := C.subschemeι
      let q := j ≫ i ≫ s
      let L := (Scheme.Modules.pullback j).obj G
      letI := isInvertible_pullbackObj j G
      ∀ dc : topologicalKrullDim C.subscheme = 1,
      genus q + 2 = Module.finrank k (globalSectionsOverField k s H) ∧
      invertibleCurveDegree k q dc.le L = 2*(genus q : ℤ)-2 ∧
      Module.finrank k (cohomologyOverField k q L 0) = genus q ∧
      Module.finrank k (cohomologyOverField k q L 1) = 1 := by
  intro D i G
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  intro z hz C j q L
  letI : Stacks.Ample.IsInvertibleModule C.subscheme L := isInvertible_pullbackObj j G
  intro dc
  let p := i ≫ s
  letI : IsProper p := inferInstanceAs (IsProper (D.subschemeι ≫ s))
  letI : IsProper q := inferInstanceAs (IsProper (C.subschemeι ≫ p))
  let O := SheafOfModules.unit C.subscheme.ringCatSheaf
  letI : O.IsCoherent := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k q
  letI : L.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k q L
  obtain ⟨one,rank⟩ := anticanonicalSectionCurveRanks s hd H anti ample t reg z hz
  obtain ⟨χO,χL⟩ := anticanonicalSectionCurveEuler s hd H anti ample t reg z hz
  change Module.finrank k (cohomologyOverField k q O 0) = 1 at one
  change Module.finrank k (cohomologyOverField k q L 0) + 2 = Module.finrank k (globalSectionsOverField k s H) at rank
  change eulerCharacteristic k q O = 3-(Module.finrank k (globalSectionsOverField k s H) : ℤ) at χO
  change eulerCharacteristic k q L = (Module.finrank k (globalSectionsOverField k s H) : ℤ)-3 at χL
  have χ (F : C.subscheme.Modules) [F.IsCoherent] := eulerCharacteristic_eq_sub_of_isZero k q F
    (isZero_cohomologyOverField_two_le k q dc.le F)
  have eig := (structureSheafCohomologyIsoCohomologyOverField k q 1).toLinearEquiv.finrank_eq
  change genus q = Module.finrank k (cohomologyOverField k q O 1) at eig
  have euO := χ O
  have euL := χ L
  have degree : invertibleCurveDegree k q dc.le L = eulerCharacteristic k q L - eulerCharacteristic k q O :=
    invertibleCurveDegree_eq_eulerCharacteristic_sub k q dc.le L
  exact ⟨by omega,by omega,by omega,by omega⟩

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- On a proper integral Gorenstein curve, the degree of the dualizing sheaf and
a surviving first cohomology class recognize the dualizing sheaf itself. -/
theorem curveDualizingIso_of_degree_of_h1 {k : Type u} [Field k] {C : Scheme.{u}}
    (f : C ⟶ Spec (.of k)) [IsCurve k f] [IsProper f] [IsGorenstein C]
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)] (dim : topologicalKrullDim C = 1)
    (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L]
    (degree : invertibleCurveDegree k f dim.le L = 2 * (genus f : ℤ) - 2)
    (h1 : 0 < Module.finrank k (cohomologyOverField k f L 1)) :
    Nonempty (L ≅ Stacks.Duality.dualizingSheafOverField f) := by
  letI := connectedSpace_of_isIso_globalSections k f
  letI := isInvertible_dualizingSheafOverField_of_connectedSpace k f dim
  letI : L.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k f L
  have hn : ¬ IsZero (cohomologyOverField k f L 1) := by
    intro zero
    letI := ModuleCat.subsingleton_of_isZero zero
    exact (Nat.ne_of_gt h1) Module.finrank_zero_of_subsingleton
  obtain ⟨a,ha⟩ := Stacks.Duality.exists_ne_zero_hom_dualizingSheaf f dim.le L
    (isQuasicoherent_of_isCoherent L) hn
  letI : IsIso a := isIso_of_invertibleCurveDegree_eq_of_hom_ne_zero k f dim.le L _ a ha
    (degree.trans (invertibleCurveDegree_dualizingSheafOverField_of_isInvertible k f dim.le).symm)
  exact ⟨asIso a⟩

set_option maxHeartbeats 600000 in
/-- On an integral regular-pair section curve, even a singular one, the restricted
anticanonical line bundle is the actual dualizing sheaf of the curve over `k`. -/
theorem anticanonicalSectionCurveDualizing {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X H)
    (t : H.sections) (reg : IsRegularSection _ _ t) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj H
    letI := isInvertible_pullbackObj i H
    ∀ (z : G.sections), IsRegularSection _ _ z →
      let C := zeroScheme D.subscheme G (z.eval (op ⊤))
      let j := C.subschemeι
      let q := j ≫ i ≫ s
      let L := (Scheme.Modules.pullback j).obj G
      topologicalKrullDim C.subscheme = 1 → IsIntegral C.subscheme →
      Nonempty (L ≅ Stacks.Duality.dualizingSheafOverField q) := by
  intro D i G
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  intro z hz C j q L dc intC
  letI : Stacks.Ample.IsInvertibleModule C.subscheme L := isInvertible_pullbackObj j G
  letI : IsProper q := inferInstanceAs (IsProper (C.subschemeι ≫ D.subschemeι ≫ s))
  letI : IsIntegral C.subscheme := intC
  letI : IsCurve k q := (isCurve_iff k q).2 ⟨{
    toIsIntegral := intC
    toIsSeparated := IsProper.toIsSeparated (f := q)
    toLocallyOfFiniteType := IsProper.toLocallyOfFiniteType (f := q)
    toQuasiCompact := ⟨fun _ _ hU => q.isProperMap.isCompact_preimage hU⟩ }, dc⟩
  letI := fixedConstants_iso q (recognitionConstantRank q)
  letI : IsGorenstein D.subscheme := Stacks.Divisors.isGorenstein_subscheme_of_isRegular_of_isEffectiveCartierDivisor
    D (isRegular_of_smooth_over_field s) ((isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).2 reg)
  letI : IsGorenstein C.subscheme := Stacks.Divisors.isGorenstein_subscheme_of_isEffectiveCartierDivisor
    C ((isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection D.subscheme G z).2 hz)
  obtain ⟨_,d,_,h1⟩ := anticanonicalSectionCurveNumerics s hd H anti ample t reg z hz dc
  exact curveDualizingIso_of_degree_of_h1 q dc L d (h1.symm ▸ Nat.zero_lt_one)

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.SheafOfModules.Invertible (tensorPowerModule mulNegOneIso tensorProductIso)

universe u

namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Two independent sections of a degree-one line bundle would give a positive degree
linear series whose dimension equals its degree, forcing genus zero. -/
theorem curveDegreeOne_sectionBound {k : Type u} [Field k] {C : Scheme.{u}}
    (f : C ⟶ Spec (.of k)) [IsCurve k f] [IsProper f]
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)] (dim : topologicalKrullDim C ≤ 1)
    (genusPos : 0 < genus f) (J : C.Modules) [inv : Stacks.Ample.IsInvertibleModule C J]
    (degree : invertibleCurveDegree k f dim J = 1) :
    Module.finrank k (cohomologyOverField k f J 0) ≤ 1 := by
  by_contra! two
  obtain ⟨v,independent⟩ := exists_linearIndependent_of_le_finrank
    (show 2 ≤ Module.finrank k (cohomologyOverField k f J 0) by omega)
  let series : LinearSeries k f dim 1 1 := {
    L := J, isInvertible := inv, degree_eq := degree,
    V := Submodule.span k (Set.range v),
    finrank_eq := by rw [finrank_span_eq_card independent, Fintype.card_fin] }
  exact (Nat.ne_of_gt genusPos) (genus_eq_zero_of_linearSeries_dimension_eq_degree f series rfl (by decide))

/-- The residual sheaf of a line bundle of degree `2g−3` has degree one, bounding its
first cohomology on an integral proper Gorenstein curve of positive genus. -/
theorem curveH1_le_one_of_degree {k : Type u} [Field k] {C : Scheme.{u}}
    (f : C ⟶ Spec (.of k)) [IsCurve k f] [IsProper f] [IsGorenstein C]
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)] (dim : topologicalKrullDim C = 1)
    (genusPos : 0 < genus f) (E : C.Modules) [Stacks.Ample.IsInvertibleModule C E]
    (degree : invertibleCurveDegree k f dim.le E = 2 * (genus f : ℤ) - 3) :
    Module.finrank k (cohomologyOverField k f E 1) ≤ 1 := by
  letI := connectedSpace_of_isIso_globalSections k f
  let W := Stacks.Duality.dualizingSheafOverField f
  letI : Stacks.Ample.IsInvertibleModule C W := isInvertible_dualizingSheafOverField_of_connectedSpace k f dim
  let Wsub := (Stacks.SheafOfModules.Tensor.sheafTensor ⟨C.toRingedSpace.presheaf, C.toRingedSpace.IsSheaf⟩).obj W
  let J : C.Modules := Wsub.obj (tensorPowerModule E (-1))
  letI : Stacks.Ample.IsInvertibleModule C J := isInvertible_tensorSheaf_tensorPowerModule_neg_one W E
  have degJ : invertibleCurveDegree k f dim.le J = 1 := by
    calc
      _ = invertibleCurveDegree k f dim.le W - invertibleCurveDegree k f dim.le E :=
        invertibleCurveDegree_tensorSheaf_tensorPowerModule_neg_one k f dim.le E W
      _ = 1 := by rw [degree, invertibleCurveDegree_dualizingSheafOverField_of_isInvertible k f dim.le]; ring
  let e := Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf C.presheaf C.ringCatSheaf.2 E
    (tensorPowerModule E (-1)) (mulNegOneIso C.presheaf C.ringCatSheaf.2 E)
  let changeOrder := Wsub.mapIso e ≪≫ Stacks.SheafOfModules.tensorSheafBraiding C.presheaf C.ringCatSheaf.2 W _
  have equal : Module.finrank k (cohomologyOverField k f J 0) = Module.finrank k (cohomologyOverField k f E 1) :=
    (finrank_cohomologyOverField_eq_of_iso k f changeOrder 0).trans
      (finrank_cohomologyOverField_zero_dualTensorDualizingSheafOverField_eq_one f dim.le E 1)
  exact equal ▸ curveDegreeOne_sectionBound f dim.le genusPos J degJ

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u
namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem restrictionH1_zero (S : CohenMacaulayCurveSituation.{u})
    (L : S.X.Modules) [Stacks.Ample.IsInvertibleModule S.X L] (Z : S.X.IdealSheafData)
    (dimZ : topologicalKrullDim Z.subscheme ≤ 0) :
    Subsingleton (cohomologyOverField S.k S.f (S.subschemeRestriction L Z) 1) := by
  let i := Z.subschemeι
  let T := (Scheme.Modules.pullback i).obj L
  let O := SheafOfModules.unit Z.subscheme.ringCatSheaf
  let A := (Scheme.Modules.pushforward i).obj O
  let sw := Stacks.SheafOfModules.Invertible.tensorLeftIsoTensorRight S.X.presheaf S.X.ringCatSheaf.2 L
  let e : S.subschemeRestriction L Z ≅ (Scheme.Modules.pushforward i).obj T :=
    sw.app A ≪≫ Stacks.AffineClosedUnion.twistPushforwardIso i L
  letI : Stacks.Ample.IsInvertibleModule Z.subscheme T := isInvertible_pullbackObj i L
  letI : T.IsCoherent := SheafOfModules.isCoherent_of_isInvertible S.k (i ≫ S.f) T
  have z := isZero_cohomologyOverField_of_topologicalKrullDim_le' S.k (i ≫ S.f) T (d := 0) dimZ (show 0 < 1 by decide)
  exact (cohomologyOverFieldIso S.k S.f e 1).toLinearEquiv.toEquiv.subsingleton_congr.mpr
    ((cohomologyOverFieldPushforwardIsoOfIsClosedImmersion S.k i S.f T 1).toLinearEquiv.toEquiv.subsingleton_congr.mp
      (ModuleCat.subsingleton_of_isZero z))

private theorem restrictionSections_onto (S : CohenMacaulayCurveSituation.{u})
    (L : S.X.Modules) [Stacks.Ample.IsInvertibleModule S.X L] (Z : S.X.IdealSheafData)
    (dimZ : topologicalKrullDim Z.subscheme ≤ 0)
    (hE : Module.finrank S.k (cohomologyOverField S.k S.f (S.idealTwist Z L) 1) ≤ 1)
    (hL : Module.finrank S.k (cohomologyOverField S.k S.f L 1) = 1) :
    Function.Surjective ((S.subschemeRestrictionπ Z L).val.app (op ⊤)) := by
  let k := S.k
  let f := S.f
  let E := S.idealTwist Z L
  letI : E.IsCoherent := fixedTest_idealTwistCoherent S L Z
  letI : L.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k f L
  letI := finiteDimensional_cohomologyOverField_of_isProper k f E 1
  letI := finiteDimensional_cohomologyOverField_of_isProper k f L 1
  let α := (cohomologyOverFieldMap k f (S.idealTwistι Z L) 1).hom
  have zero := restrictionH1_zero S L Z dimZ
  obtain ⟨δ,_,ab,bc,ca⟩ := exists_cohomologyOverField_longExactSequence k f
    (S.shortExact_idealTwistι_subschemeRestrictionπ Z L)
  have sur : Function.Surjective α := fun y => (ab 1 y).mp (zero.elim _ _)
  have lower := LinearMap.finrank_le_finrank_of_surjective sur
  have eq : Module.finrank k (cohomologyOverField k f E 1) = Module.finrank k (cohomologyOverField k f L 1) := by
    change Module.finrank k (cohomologyOverField k f E 1) ≤ 1 at hE
    change Module.finrank k (cohomologyOverField k f L 1) = 1 at hL
    exact le_antisymm (hL.symm ▸ hE) lower
  have inj : Function.Injective α := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr sur
  have onto : Function.Surjective (cohomologyOverFieldMap k f (S.subschemeRestrictionπ Z L) 0).hom := by
    intro y
    apply (bc 0 y).mp
    apply inj
    exact ((ca 0 ((δ 0).hom y)).mpr ⟨y,rfl⟩).trans (map_zero α).symm
  intro y
  obtain ⟨a,ha⟩ := onto ((cohomologyOverFieldZeroEquivSections k f _).symm y)
  refine ⟨cohomologyOverFieldZeroEquivSections k f L a, ?_⟩
  have trans := cohomologyOverFieldZeroEquivSections_cohomologyOverFieldMap k f (S.subschemeRestrictionπ Z L) a
  rw [ha] at trans
  exact trans.symm.trans (Equiv.apply_symm_apply _ y)

/-- Restriction to a finite closed test is onto when its twisted ideal has
at most one first cohomology class and the line bundle has exactly one. -/
alias anticanonicalCurve_restrictionSections_onto := restrictionSections_onto

set_option maxHeartbeats 800000 in
/-- A smooth proper integral curve of positive genus has no base point in a line
bundle of canonical degree whose first cohomology has dimension one. -/
theorem smoothCurve_canonicalDegree_generates {k : Type u} [Field k] [IsAlgClosed k]
    {C : Scheme.{u}} (f : C ⟶ Spec (.of k)) [IsCurve k f] [IsProper f] [Smooth f]
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)] (dim : topologicalKrullDim C = 1)
    (genusPos : 0 < genus f) (L : C.Modules) [invL : Stacks.Ample.IsInvertibleModule C L]
    (degree : invertibleCurveDegree k f dim.le L = 2*(genus f : ℤ)-2)
    (h1 : Module.finrank k (cohomologyOverField k f L 1) = 1) :
    Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(L, ⊤) → Γ(L, ⊤)) := by
  classical
  let S : CohenMacaulayCurveSituation := { k := k, X := C, f := f, dimension_one := dim }
  letI : IsGorenstein C := isGorenstein_of_isRegular C (isRegular_of_smooth_over_field f)
  apply generatesStalks_of_forall_isClosed_exists_mem_nonvanishingLocus f L id
  intro x hx
  let p : Spec (.of k) ⟶ S.X := pointOfClosedPoint f x hx
  let Z := p.ker
  have tri : p ≫ f = 𝟙 _ := pointOfClosedPoint_comp f x hx
  letI : IsClosedImmersion p := isClosedImmersion_of_comp_eq_id f p tri
  have lengthOne : IsZeroDimensionalOfDegree (p ≫ f) 1 := by
    rw [tri]
    exact ⟨topologicalKrullDim_zero_of_discreteTopology _, finrank_globalSections_eq_one k (𝟙 _)⟩
  obtain ⟨dimZ,len⟩ := S.subschemeDegree_ker_eq_of_isZeroDimensionalOfDegree p lengthOne
  let P := S.idealSheafModule Z
  let E := S.idealTwist Z L
  letI invP : Stacks.Ample.IsInvertibleModule C P := isEffectiveCartierDivisor_ker_pointOfClosedPoint k f hx
  letI : Stacks.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 P :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ invP
  letI : Stacks.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ invL
  letI : Stacks.Ample.IsInvertibleModule C E := Stacks.InvertibleBridge.isInvertible_iff.mpr
    (Stacks.SheafOfModules.isInvertible_tensorSheaf C.presheaf C.ringCatSheaf.2 L P)
  have degE : invertibleCurveDegree k f dim.le E = 2*(genus f : ℤ)-3 := by
    letI : E.IsCoherent := fixedTest_idealTwistCoherent S L Z
    letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k f
    have degEq := invertibleCurveDegree_eq_eulerCharacteristic_sub k f dim.le E
    have chiE := fixedTest_twistedIdealEuler S L Z dimZ
    change eulerCharacteristic k f E = invertibleCurveDegree k f dim.le L + 1 - (genus f : ℤ) - S.subschemeDegree Z at chiE
    change S.subschemeDegree Z = 1 at len
    rw [len,degree] at chiE
    rw [degEq,chiE,eulerCharacteristic_unit_eq_one_sub_genus k f dim.le]
    push_cast
    ring
  have eval := restrictionSections_onto S L Z dimZ (curveH1_le_one_of_degree f dim genusPos E degE) h1
  have onto : Function.Surjective (pullbackSectionTop p L) := by
    rw [← Scheme.Hom.toImage_imageι p]
    exact surjective_pullbackSectionTop_comp_of_isIso _ _ L (S.surjective_pullbackSectionTop_subschemeι Z L eval)
  let T := (Scheme.Modules.pullback p).obj L
  letI : Stacks.Ample.IsInvertibleModule (Spec (.of k)) T := isInvertible_pullbackObj p L
  let z := IsLocalRing.closedPoint k
  obtain ⟨b,hb⟩ := exists_mem_nonvanishingLocus_of_subsingleton T z
  obtain ⟨a,ha⟩ := onto b
  have pb : z ∈ Stacks.Ample.nonvanishingLocus T (pullbackSectionTop p L a) := by rw [ha]; exact hb
  have atPoint := (Stacks.NonvanishingPullback.mem_nonvanishingLocus_pullback_iff p L a z).mp pb
  refine ⟨a, ?_⟩
  change p z ∈ Stacks.Ample.nonvanishingLocus L a at atPoint
  simpa only [p, pointOfClosedPoint_apply, id_eq] using atPoint

set_option maxHeartbeats 600000 in
/-- A single smooth complete-intersection section curve suffices for global generation
of the complete anticanonical system on the original threefold. -/
theorem anticanonicalGeneration_of_smoothSectionCurve {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X H)
    (t : H.sections) (reg : IsRegularSection _ _ t) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj H
    letI := isInvertible_pullbackObj i H
    ∀ (z : G.sections), IsRegularSection _ _ z →
      let C := zeroScheme D.subscheme G (z.eval (op ⊤))
      let q := C.subschemeι ≫ i ≫ s
      topologicalKrullDim C.subscheme = 1 → Smooth q →
      Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(H, ⊤) → Γ(H, ⊤)) := by
  intro D i G
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  intro z hz C q dc smooth
  letI : Smooth q := smooth
  letI : IsProper q := inferInstanceAs (IsProper (C.subschemeι ≫ D.subschemeι ≫ s))
  let L := (Scheme.Modules.pullback C.subschemeι).obj G
  letI : Stacks.Ample.IsInvertibleModule C.subscheme L := isInvertible_pullbackObj C.subschemeι G
  letI := fixedConstants_iso q (anticanonicalSectionCurveRanks s hd H anti ample t reg z hz).1
  letI := connectedSpace_of_isIso_globalSections k q
  letI := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth q
  letI : IsCurve k q := (isCurve_iff k q).2 ⟨{
    toIsIntegral := inferInstance
    toIsSeparated := IsProper.toIsSeparated (f := q)
    toLocallyOfFiniteType := IsProper.toLocallyOfFiniteType (f := q)
    toQuasiCompact := ⟨fun _ _ hU => q.isProperMap.isCompact_preimage hU⟩ },dc⟩
  obtain ⟨g,deg,_,h1⟩ := anticanonicalSectionCurveNumerics s hd H anti ample t reg z hz dc
  change genus q + 2 = Module.finrank k (globalSectionsOverField k s H) at g
  have vol := anticanonicalVolume_eq_twice_sections_sub_six s hd H anti ample
  have pos := selfIntersectionNumber_pos k s (𝟙 X) 3 hd H ample
  have gpos : 0 < genus q := by omega
  exact anticanonicalGeneration_of_sectionCurve s hd H anti ample t reg z hz
    (smoothCurve_canonicalDegree_generates q dc gpos L deg h1)

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.NonvanishingOpen (nonvanishingOpen)

universe u
namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Any finite collection of anticanonical sections outside a chosen line of
sections is simultaneously nonvanishing at a closed point of its actual divisor. -/
theorem primitiveMember_closedPoint_avoid_sections {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) (H : X.Modules) [inv : Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X H)
    (gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H inv)))
    (a : globalSectionsOverField k s H) (nonzero : a ≠ 0)
    (T : Finset (globalSectionsOverField k s H)) (disjoint : ∀ b ∈ T, b ∉ Submodule.span k {a}) :
    ∃ x : X, IsClosed ({x} : Set X) ∧ x ∈ (zeroScheme X H a).support ∧
      ∀ b ∈ T, x ∈ nonvanishingOpen X H b := by
  classical
  let t := Stacks.SheafOfModules.sectionsOfTop H a
  have val : t.eval (op ⊤) = a := Stacks.SheafOfModules.sectionsOfTop_eval_top H a
  let D := zeroScheme X H a
  letI : IsIntegral D.subscheme := by
    simpa only [D, val] using primitiveAmpleMember_isIntegral s dim H ample gen t (val.trans_ne nonzero)
  have ker : LinearMap.ker (recognitionRestriction s H D.subschemeι) = Submodule.span k {a} := by
    let kernelAt (b : globalSectionsOverField k s H) : Prop :=
      LinearMap.ker (recognitionRestriction s H (zeroScheme X H b).subschemeι) = Submodule.span k {b}
    exact (congrArg kernelAt val).mp
      (anticanonicalMemberKernel s dim H anti ample t (val.trans_ne nonzero)).2
  have avoids (b) (hb : b ∈ T) : D.subschemeι (genericPoint D.subscheme) ∈ nonvanishingOpen X H b := by
    apply fixedPrime_nonvanishing D H b
    intro zero
    apply disjoint b hb
    rw [← ker]
    exact (pullbackGlobalSections_eq_pullbackSectionTop D.subschemeι H b).symm.trans zero
  let U : Set X := ⋂ b ∈ T, (nonvanishingOpen X H b : Set X)
  have hU : IsOpen U := isOpen_biInter_finset (fun b _ => (nonvanishingOpen X H b).isOpen)
  have ne : ((D.support : Set X) ∩ U).Nonempty := ⟨D.subschemeι (genericPoint D.subscheme),
    (genericPoint D.subscheme).2, Set.mem_iInter.mpr (fun b => Set.mem_iInter.mpr (avoids b))⟩
  letI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace s
  obtain ⟨x,⟨hd,hu⟩,hc⟩ := nonempty_inter_closedPoints ne (D.support.isClosed.isLocallyClosed.inter hU.isLocallyClosed)
  exact ⟨x, mem_closedPoints_iff.mp hc, hd, fun b hb => Set.mem_iInter.mp (Set.mem_iInter.mp hu b) hb⟩

private theorem net_line_conditions {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    (v : Fin 3 → V) (hv : LinearIndependent k v) (a : k) :
    v 0 - a • v 2 ≠ 0 ∧ v 2 ∉ Submodule.span k {v 0 - a • v 2} ∧
      ∀ b : k, v 1 - b • v 2 ∉ Submodule.span k {v 0 - a • v 2} := by
  let e := Fintype.linearCombination k v
  have inj : Function.Injective e := hv.fintypeLinearCombination_injective
  have first : e ![1,0,-a] = v 0 - a • v 2 := by
    simp [e,Fintype.linearCombination_apply,Fin.sum_univ_succ,sub_eq_add_neg]
  have last : e ![0,0,1] = v 2 := by simp [e,Fintype.linearCombination_apply,Fin.sum_univ_succ]
  have second (b : k) : e ![0,1,-b] = v 1 - b • v 2 := by
    simp [e,Fintype.linearCombination_apply,Fin.sum_univ_succ,sub_eq_add_neg]
  constructor
  · intro z
    have eq := inj ((first.trans z).trans (map_zero e).symm)
    have := congrFun eq (0 : Fin 3)
    simpa using this
  constructor
  · intro h
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp h
    have eq := inj (show e (r • ![1,0,-a]) = e ![0,0,1] by rw [map_smul,first,last,hr])
    have r0 : r = 0 := by simpa [smul_eq_mul] using congrFun eq (0 : Fin 3)
    simpa [r0] using congrFun eq (2 : Fin 3)
  · intro b h
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp h
    have eq := inj (show e (r • ![1,0,-a]) = e ![0,1,-b] by rw [map_smul,first,second,hr])
    simpa [smul_eq_mul] using congrFun eq (1 : Fin 3)

/-- For a net of three independent original anticanonical sections, on the chart
where the third section is nonzero each prescribed value of the first ratio meets
infinitely many distinct values of the second ratio. The witnesses are `k`-points. -/
theorem anticanonicalNet_point_on_line_avoiding {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) :
    let H := sheafDual (canonicalBundle s)
    letI invH : Stacks.Ample.IsInvertibleModule X H := PanelG.threefoldAnticanonicalInvertible s dim
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).2 invH
    Scheme.Modules.IsAmple X H → MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ L : X.picardGroup, X.picardClass H cls = r • L} 1 →
    ∀ (v : Fin 3 → globalSectionsOverField k s H), LinearIndependent k v →
      ∀ (a : k) (T : Finset k), ∃ p : Spec (.of k) ⟶ X, p ≫ s = 𝟙 _ ∧
        let x := p (IsLocalRing.closedPoint k)
        x ∈ (zeroScheme X H (v 0 - a • v 2)).support ∧ x ∈ nonvanishingOpen X H (v 2) ∧
        ∀ b ∈ T, x ∈ nonvanishingOpen X H (v 1 - b • v 2) := by
  classical
  let H := sheafDual (canonicalBundle s)
  letI invH : Stacks.Ample.IsInvertibleModule X H := PanelG.threefoldAnticanonicalInvertible s dim
  refine fun amp rho index v hv a T => ?_
  let B := T.image (fun b => v 1 - b • v 2)
  let S := insert (v 2) B
  obtain ⟨ne,c,rest⟩ := net_line_conditions v hv a
  have ok (b) (hb : b ∈ S) : b ∉ Submodule.span k {v 0 - a • v 2} := by
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact c
    · obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hb
      exact rest m
  obtain ⟨x,cl,onD,avoid⟩ := primitiveMember_closedPoint_avoid_sections s dim H (Iso.refl H) amp
    (indexOneAnticanonicalGenerator s dim amp rho index) (v 0 - a • v 2) ne S ok
  refine ⟨pointOfClosedPoint s x cl, pointOfClosedPoint_comp s x cl, ?_⟩
  simp only [pointOfClosedPoint_apply]
  exact ⟨onD, avoid _ (Finset.mem_insert_self _ _),
    fun b hb => avoid _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb))⟩

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory
open Stacks.NonvanishingOpen (nonvanishingOpen)
open scoped Stacks.ModuleStalk

universe u
namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- At a point over the original field, a section may be divided by a nonvanishing section
in the one-dimensional residue fibre. The equality of values is expressed by an actual zero. -/
theorem sectionRatio_at_rationalPoint {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (a c : globalSectionsOverField k s H) (p : Spec (.of k) ⟶ X) (overBase : p ≫ s = 𝟙 _)
    (nonzero : p (IsLocalRing.closedPoint k) ∈ nonvanishingOpen X H c) :
    ∃ b : k, p (IsLocalRing.closedPoint k) ∈ (zeroScheme X H (a - b • c)).support := by
  classical
  let act (z : Γ(X, ⊤)) (v : Γ(H, ⊤)) : Γ(H, ⊤) := z • v
  let x := p (IsLocalRing.closedPoint k)
  obtain ⟨r,hr⟩ := Stacks.SectionProduct.exists_smul_Γgerm H c nonzero ((H.presheaf.Γgerm x).hom a)
  obtain ⟨b,hb⟩ := GenusOne.exists_sub_Γgerm_mem_maximalIdeal s p overBase r
  have scalar : (b • c : globalSectionsOverField k s H) = act (GenusOne.globalSectionsHom s b) c := by
    change act (((Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ ⊤ (by simp)).hom b) c = _
    exact congrArg (fun z : Γ(X, ⊤) => act z c)
      (ConcreteCategory.congr_hom (appLE_top_top_eq_appTop s (by simp)) ((Scheme.ΓSpecIso (.of k)).inv b))
  have germ := (congrArg (fun v : Γ(H, ⊤) => (H.presheaf.Γgerm x).hom v) scalar).trans
    (Stacks.ModuleStalk.Γgerm_smul H x (GenusOne.globalSectionsHom s b) c)
  refine ⟨b, ?_⟩
  by_contra hx
  have hx' := (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme H (a - b • c) x).mpr hx
  apply (Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff X H (a - b • c) x).mp hx'
  rw [map_sub, germ, hr, ← sub_smul]
  exact Stacks.ModuleStalk.smul_mem_maximalSmul_of_mem_maximalIdeal (M := H) hb _

/-- The two ratios of any independent anticanonical net on its denominator chart meet the
complement of every proper polynomial hypersurface of the affine plane, at an original-field
point. Here `P : k[X][Y]` is evaluated at the two actual residue-fibre ratios `a,b`. -/
theorem anticanonicalNet_avoids_bivariatePolynomial {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) :
    let H := sheafDual (canonicalBundle s)
    letI invH : Stacks.Ample.IsInvertibleModule X H := PanelG.threefoldAnticanonicalInvertible s dim
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).2 invH
    Scheme.Modules.IsAmple X H → MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ L : X.picardGroup, X.picardClass H cls = r • L} 1 →
    ∀ (v : Fin 3 → globalSectionsOverField k s H), LinearIndependent k v →
      ∀ P : Polynomial (Polynomial k), P ≠ 0 →
        ∃ (a b : k) (p : Spec (.of k) ⟶ X), p ≫ s = 𝟙 _ ∧
          (P.map (Polynomial.evalRingHom a)).eval b ≠ 0 ∧
          let x := p (IsLocalRing.closedPoint k)
          x ∈ nonvanishingOpen X H (v 2) ∧
            x ∈ (zeroScheme X H (v 0 - a • v 2)).support ∧
            x ∈ (zeroScheme X H (v 1 - b • v 2)).support := by
  classical
  let H := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X H := PanelG.threefoldAnticanonicalInvertible s dim
  refine fun amp rho index v hv P hp => ?_
  obtain ⟨i,hi⟩ : ∃ i, P.coeff i ≠ 0 := by
    by_contra! h
    exact hp (Polynomial.ext (fun i => by simpa using h i))
  obtain ⟨a,ha⟩ : ∃ a : k, (P.coeff i).eval a ≠ 0 := by
    by_contra! h
    exact hi (Polynomial.funext (fun x => by simpa using h x))
  let Q := P.map (Polynomial.evalRingHom a)
  have hQ : Q ≠ 0 := by
    intro h
    apply ha
    simpa [Q,Polynomial.coeff_map] using congrArg (fun q : Polynomial k => q.coeff i) h
  obtain ⟨p,overBase,first,chart,avoid⟩ := anticanonicalNet_point_on_line_avoiding s dim amp rho
    index v hv a Q.roots.toFinset
  obtain ⟨b,second⟩ := sectionRatio_at_rationalPoint s H (v 1) (v 2) p overBase chart
  refine ⟨a,b,p,overBase,?_,chart,first,second⟩
  intro h
  have hb : b ∈ Q.roots.toFinset := by
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ).mpr h)
  exact (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme H (v 1 - b • v 2) _).mp
    (avoid b hb) second

end FanoThreefolds.PanelE

end
