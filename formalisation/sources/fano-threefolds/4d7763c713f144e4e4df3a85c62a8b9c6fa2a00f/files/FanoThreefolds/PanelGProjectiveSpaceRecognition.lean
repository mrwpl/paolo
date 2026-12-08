import FanoThreefolds.PanelGProjectiveSpaceTarget
import FanoThreefolds.PanelGIndexBoundVanishing
import FanoThreefolds.DegreeOneRegularPairCartier
import FanoThreefolds.DegreeOneSectionRingCohomology
import FanoThreefolds.PanelBCartierCutDegree
import FanoThreefolds.RecognitionGeneration
import StacksFrontier.AlgebraicGeometry.IrreducibleComponentSubscheme.Basic

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.Ample (tensorPowModule tensorPowModuleAddIso tensorPowModuleZeroIso tensorPowModuleOneIso)
open Stacks.ProjectiveFromSections (GeneratesStalks)
open Stacks.SheafOfModules (schemeTensorPower)

universe u
namespace FanoThreefolds.PanelG

attribute [local instance] recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance recognitionMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- In dimension zero a local representative of a germ on an integral scheme is global. -/
private theorem generatesAtDimensionZero {X : Scheme.{u}} [IsIntegral X]
    (hd : topologicalKrullDim X ≤ 0) (H : X.Modules) :
    GeneratesStalks (id : Γ(H, ⊤) → Γ(H, ⊤)) := by
  classical
  letI := StacksTag09NX.subsingleton_of_topologicalKrullDim_le_zero X hd
  intro x w
  obtain ⟨U, hx, a, ha⟩ := TopCat.Presheaf.exists_germ_eq (C := Ab.{u}) H.presheaf w
  have hU : U = ⊤ := TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun y =>
    (Subsingleton.elim x y) ▸ hx)
  subst U
  change (H.presheaf.Γgerm x).hom a = w at ha
  refine ⟨{a}, fun _ => 1, ?_⟩
  simpa only [Finset.sum_singleton, one_smul, id_eq] using ha.symm

/-- Cut by a nonzero section. Degree one makes each nonempty Cartier member integral,
while vanishing of the preceding twist lifts its complete system. -/
private theorem degreeOneGenerates {k : Type u} [Field k] [IsAlgClosed k] (d : ℕ) :
    ∀ {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s] [IsIntegral X]
      (hd : topologicalKrullDim X = (d : WithBot ℕ∞)) (H : X.Modules)
      [Stacks.Ample.IsInvertibleModule X H], IsCohenMacaulay X → Scheme.Modules.IsAmple X H →
      selfIntersectionNumber k s (𝟙 X) d hd.le H = 1 →
      Module.finrank k (globalSectionsOverField k s H) = d + 1 →
      (∀ n : ℤ, -(d : ℤ) ≤ n → ∀ q : ℕ, 0 < q →
        Subsingleton (cohomologyOverField k s (tensorPowModule X H n) q)) →
      GeneratesStalks (id : Γ(H, ⊤) → Γ(H, ⊤)) := by
  induction d with
  | zero =>
    intro X s _ _ hd H _ _ _ _ _ _
    exact generatesAtDimensionZero (by simpa using hd.le) H
  | succ d ih =>
    intro X s _ _ hd H _ cm ample degree count van
    letI : Nontrivial (globalSectionsOverField k s H) :=
      Module.nontrivial_of_finrank_pos (R := k) (by omega)
    obtain ⟨a, ha⟩ := exists_ne (0 : globalSectionsOverField k s H)
    let t := Stacks.SheafOfModules.sectionsOfTop H (a : Γ(H, ⊤))
    have reg := isRegularSection_of_eval_top_ne_zero H t
      ((Stacks.SheafOfModules.sectionsOfTop_eval_top H _).trans_ne ha)
    let D := zeroScheme X H (t.eval (op ⊤))
    let i := D.subschemeι
    let p := i ≫ s
    let G := (Scheme.Modules.pullback i).obj H
    letI : IsProper p := inferInstanceAs (IsProper (D.subschemeι ≫ s))
    letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
    have vO := (cohomologyOverFieldIso k s (tensorPowModuleZeroIso X H) 1).toLinearEquiv.toEquiv.subsingleton_congr.mp
      (van 0 (by omega) 1 (by decide))
    obtain ⟨onto, ranks⟩ := restriction_to_regular_member s H t reg (recognitionConstantRank s) vO
    apply recognitionGenerates_of_member H _ onto
    rcases isEmpty_or_nonempty D.subscheme with empty | nonemptyD
    · exact fun x => (empty.false x).elim
    letI : Stacks.Divisors.IsEffectiveCartierDivisor D :=
      (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).2 reg
    have dimD := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k s D inferInstance hd
    let divisor := invertibleSheafIsoZeroSchemeOfIsRegularSection H t reg
    have cut := intersectionNumber_eq_of_isEffectiveCartierDivisor k s (𝟙 X) d hd.le
      (fun _ => H) D dimD.le ((Scheme.Modules.pullbackId X).app H ≪≫ divisor)
    have degD : selfIntersectionNumber k s i d dimD.le H = 1 := by
      change intersectionNumber k s D.subschemeι d dimD.le (fun _ => H) = 1
      simpa only [Category.comp_id] using cut.symm.trans degree
    letI : IsIntegral D.subscheme :=
      DegreeOneResume.cartierIntegralOfDegreeOne s d hd D inferInstance H ample cm dimD degD
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
    have cutDegree := PanelB.selfIntersection_cartier_cut s i d hd.le dimD H D
      (Scheme.IdealSheafData.ker_subschemeι D) dimD.le divisor
    apply ih p dimD G (cartierCutCohenMacaulay D inferInstance cm)
      (Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion i H ample) (cutDegree.trans degree)
    · change Module.finrank k (globalSectionsOverField k p G) + 1 = _ at ranks
      omega
    · intro n hn q hq
      exact DegreeOneResume.regularPowerCutCohomologyZero s H t reg n q
        (van n (by omega) q hq) (van (n-1) (by omega) (q+1) (by omega))

/-- Kodaira vanishing for the twists used in the successive Cartier sequences. -/
private theorem indexFourVanishing {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [hX : IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
    [anti : Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s))]
    (ample : Scheme.Modules.IsAmple X H)
    (root : Nonempty (sheafDual (canonicalBundle s) ≅ schemeTensorPower X H hH 4))
    (n : ℤ) (hn : -3 ≤ n) (q : ℕ) (hq : 0 < q) :
    Subsingleton (cohomologyOverField k s (tensorPowModule X H n) q) := by
  let P := tensorPowModule X H
  let W := canonicalBundle s
  let A := sheafDual W
  letI : MMP.Mori.IsVariety k s := hX.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 hd
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 W :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ W).2
      (Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3)
  let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 anti
  have coeff := (tensorPowerIso_iff_picardClass_eq_zsmul A H a hH 4).1 root
  obtain ⟨e⟩ := (X.picardClass_eq_iff A (P 4) a _).1
    (coeff.trans (PanelB.DegreeBound.amplePower_picardClass H 4).symm)
  let ev : A ⊗ W ≅ 𝟙_ X.Modules :=
    @asIso _ _ _ _ (Stacks.SheafOfModules.evaluation X.presheaf X.ringCatSheaf.2 W)
      (Stacks.SheafOfModules.Invertible.isIso_evaluation X.presheaf X.ringCatSheaf.2 W)
  let canon : W ≅ P (-4) := Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf
    X.presheaf X.ringCatSheaf.2 (P 4) W (whiskerRightIso e.symm W ≪≫ ev) ≪≫
    (recognitionInversePowerIsoDual H 4).some.symm
  let m := (4+n).toNat
  have hm : 0 < m := by dsimp [m]; omega
  let shift : W ⊗ P (m : ℤ) ≅ P n := whiskerRightIso canon _ ≪≫
    tensorPowModuleAddIso X H (-4) m ≪≫ eqToIso (congrArg P (by dsimp [m]; omega))
  exact recognitionCanonicalTwistVanishing s hd (P (m : ℤ))
    (Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H m hm
      ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).1 ample)) shift q hq

/-- Interpolation at 0, −1, −2, −3 gives both the hyperplane cube and the number of sections. -/
private theorem indexFourNumerics {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
    [Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s))]
    (ample : Scheme.Modules.IsAmple X H)
    (root : Nonempty (sheafDual (canonicalBundle s) ≅ schemeTensorPower X H hH 4)) :
    selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 1 ∧
    Module.finrank k (globalSectionsOverField k s H) = 4 := by
  let P := tensorPowModule X H
  letI (n : ℤ) : (P n).IsCoherent := SheafOfModules.isCoherent_of_isInvertible k s _
  let χ (n : ℤ) := eulerCharacteristic k s (P n)
  obtain ⟨one, roots⟩ := eulerValuesOfAnticanonicalRoot s hd H hH ample 4 (by decide) root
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
  have r₃ : χ (-3) = 0 := roots 3 (by decide) (by decide)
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
  have coeff : (6 : ℚ) * p.coeff 3 = 1 := by linarith only [a,b,c,d]
  have four : (χ 1 : ℚ) = 4 := by linarith only [a,b,c,d,e]
  constructor
  · have cubeQ : (selfIntersectionNumber k s (𝟙 X) 3 hd.le H : ℚ) = 1 :=
      volume.trans (by simpa [Nat.factorial] using coeff)
    exact_mod_cast cubeQ
  · have val := recognitionEulerSingle s (P 1) 0 (fun q hq =>
      indexFourVanishing s hd H hH ample root 1 (by decide) q (Nat.pos_of_ne_zero hq))
    simp only [pow_zero, one_mul] at val
    have rank : (Module.finrank k (cohomologyOverField k s (P 1) 0) : ℤ) = 4 :=
      val.symm.trans (by exact_mod_cast four : χ 1 = 4)
    rw [finrank_globalSectionsOverField, ← finrank_cohomologyOverField_eq_of_iso k s (tensorPowModuleOneIso X H) 0]
    exact_mod_cast rank

/-- The complete system of the supplied fourth root has four sections, generates at
all points, and has degree one. -/
theorem indexFourLinearSystem {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
    [Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s))]
    (ample : Scheme.Modules.IsAmple X H)
    (root : Nonempty (sheafDual (canonicalBundle s) ≅ schemeTensorPower X H hH 4)) :
    selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 1 ∧
      Module.finrank k (globalSectionsOverField k s H) = 4 ∧
      GeneratesStalks (id : Γ(H, ⊤) → Γ(H, ⊤)) := by
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  obtain ⟨cube, count⟩ := indexFourNumerics s hd H hH ample root
  exact ⟨cube, count, degreeOneGenerates 3 s hd H
    (isCohenMacaulay_of_isRegular (isRegular_of_smooth_over_field s)) ample cube count
    (indexFourVanishing s hd H hH ample root)⟩

end FanoThreefolds.PanelG
