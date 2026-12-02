import FanoThreefolds.CubicGeometry
import FanoThreefolds.CubicPicardRestriction
import StacksFrontier.AlgebraicGeometry.AmpleH1Vanishing.Basic
import StacksFrontier.AlgebraicGeometry.ClosedImmersionCohomology.GlobalSheafCohomology
import StacksFrontier.AlgebraicGeometry.DivisorSum.Basic
import StacksFrontier.AlgebraicGeometry.PuncturedSpectrumPicard.PicardRestrictionPullback
import StacksFrontier.AlgebraicGeometry.Thickenings.InfinitesimalTower

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.ProjectiveSpace.Cohomology
open Stacks.Cohomology.ModuleComparison

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds

attribute [local implicit_reducible] TopCat.Sheaf
  structureSheafRing SheafOfModules.toSheaf
attribute [local instance] Stacks.Thickenings.hasExtAbelianSheaf

/-- The ideal sequence of a closed immersion, with all three terms in the scheme's
native category of modules. This comparison is made before taking derived functors. -/
private theorem exists_schemeIdealSequence {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i] :
    ∃ S : ShortComplex Y.Modules, S.ShortExact ∧ S.X₁ = Stacks.Thickenings.idealModuleSheaf i ∧
      S.X₂ = _root_.SheafOfModules.unit Y.ringCatSheaf ∧
      S.X₃ = (Scheme.Modules.pushforward i).obj (_root_.SheafOfModules.unit Z.ringCatSheaf) := by
  let g := _root_.SheafOfModules.unitToPushforwardObjUnit
    (RingedSpaceModuleAdjunction.structureSheafHom i.toLRSHom.toShHom)
  let S : ShortComplex (_root_.SheafOfModules.{u} (structureSheafRing Y.toSheafedSpace)) :=
    ShortComplex.mk (kernel.ι g) g (kernel.condition g)
  have hS : S.ShortExact := Stacks.Cohomology.AmpleH1.shortExact_idealSheaf i
  let T : ShortComplex Y.Modules := S
  exact ⟨T, hS, rfl, rfl, rfl⟩

/-- An effective Cartier divisor in projective four-space has vanishing first and second
structure-sheaf cohomology. This includes nonreduced divisors and all their positive multiples. -/
theorem isZero_structureSheaf_of_cartier_projectiveFour
    (k : Type u) [Field k] (D : (AlgebraicGeometry.Proj (polyGrading k 4)).IdealSheafData)
    (hD : Stacks.Divisors.IsEffectiveCartierDivisor D) (q : ℕ) (hq : 1 ≤ q) (hq' : q ≤ 2) :
    IsZero (Hgroup D.subscheme.ringCatSheaf ⊤ q
      (_root_.SheafOfModules.unit D.subscheme.ringCatSheaf)) := by
  let P := AlgebraicGeometry.Proj (polyGrading k 4)
  let I := Stacks.ClosedImmersion.idealSheaf D.subschemeι.toLRSHom.toShHom
  obtain ⟨d, ⟨e⟩⟩ := Stacks.PicardUFD.exists_iso_twistingSheaf_general k 4 I
    (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry P.presheaf P.ringCatIsSheaf I hD)
  have hu := isZero_rightDerived_sections_unit k 4 q (isZero_twistCohomology k 4 0 q (by omega))
  have hi := (isZero_rightDerived_sections_twistingSheaf k 4 (q + 1) d
    (isZero_twistCohomology k 4 d (q + 1) (by omega))).of_iso
      (((Stacks.Cohomology.sectionsFunctor P ⊤).rightDerived (q + 1)).mapIso e)
  apply (Stacks.Cohomology.ClosedImmersion.isZero_hgroup_iff_pushforward D.subschemeι _ q).mpr
  apply (isZero_rightDerived_evaluation_iff_isZero_hgroup P.ringCatSheaf ⊤ q _).mp
  obtain ⟨S, hseq, h₁, h₂, h₃⟩ := exists_schemeIdealSequence D.subschemeι
  let Q := Stacks.Cohomology.sectionsFunctor P ⊤
  have res : IsZero ((Q.rightDerived q).obj S.X₃) :=
    Stacks.Cohomology.RightDerivedDelta.isZero_rightDerived_X₃ hseq Q q
      (h₂ ▸ hu) (h₁ ▸ hi)
  rwa [h₃] at res

/-- For a first-order thickening, the additive ideal sequence kills the obstruction to
lifting line bundles whenever the two adjacent structure-sheaf cohomology groups vanish. -/
theorem thickening_picard_obstruction_zero
    {Z Y : Scheme.{u}} (i : Z ⟶ Y) (hi : Stacks.Thickenings.IsFirstOrderThickening i)
    (h₁ : IsZero (Hgroup Z.ringCatSheaf ⊤ 1 (_root_.SheafOfModules.unit Z.ringCatSheaf)))
    (h₂ : IsZero (Hgroup Y.ringCatSheaf ⊤ 2 (_root_.SheafOfModules.unit Y.ringCatSheaf)))
    (x : CategoryTheory.Sheaf.H.{u} (Stacks.Thickenings.idealAddSheafOnSub i) 2) : x = 0 := by
  letI : IsClosedImmersion i := hi.1
  have hpush := (Stacks.Cohomology.ClosedImmersion.isZero_hgroup_iff_pushforward i _ 1).mp h₁
  have hker : IsZero (Hgroup Y.ringCatSheaf ⊤ 2 (Stacks.Thickenings.idealModuleSheaf i)) := by
    apply (isZero_rightDerived_evaluation_iff_isZero_hgroup Y.ringCatSheaf ⊤ 2 _).mp
    obtain ⟨S, hseq, e₁, e₂, e₃⟩ := exists_schemeIdealSequence i
    let Q := Stacks.Cohomology.sectionsFunctor Y ⊤
    have res : IsZero ((Q.rightDerived (1 + 1)).obj S.X₁) :=
      Stacks.Cohomology.RightDerivedDelta.isZero_rightDerived_succ_X₁ hseq Q 1
        (e₃ ▸ (isZero_rightDerived_evaluation_iff_isZero_hgroup Y.ringCatSheaf ⊤ 1 _).mpr hpush)
        (e₂ ▸ (isZero_rightDerived_evaluation_iff_isZero_hgroup Y.ringCatSheaf ⊤ 2 _).mpr h₂)
    rwa [e₁] at res
  let e := Stacks.Thickenings.idealCohomologyEquiv i hi 2
  exact e.map_eq_zero_iff.mp (eq_zero_sheafH_of_isZero_schemeHgroupTop Y 2 _ hker (e x))

/-- The successive closed schemes cut out by the actual powers of a quasi-coherent ideal. -/
noncomputable def idealPowerThickeningTower {X : Scheme.{u}} (D : X.IdealSheafData) :
    Stacks.PuncturedSpectrumPicard.ThickeningTower.{u} where
  obj n := (D ^ (n + 1)).subscheme
  hom n := Scheme.IdealSheafData.inclusion
    (Stacks.Thickenings.idealSheaf_pow_le_pow_right (I := D) (Nat.le_succ (n + 1)))
  isFirstOrderThickening n := Stacks.Thickenings.isFirstOrderThickening_inclusion_of_sq_le _
    (by rw [← pow_mul]; exact Stacks.Thickenings.idealSheaf_pow_le_pow_right (by omega))

/-- Every Picard class of an effective Cartier divisor in projective four-space lifts to
a compatible family of actual Picard classes on all its ideal-power neighbourhoods. -/
theorem exists_compatible_picard_idealPowers
    (k : Type u) [Field k] (D : (AlgebraicGeometry.Proj (polyGrading k 4)).IdealSheafData)
    (hD : Stacks.Divisors.IsEffectiveCartierDivisor D)
    (c₀ : Stacks.Picard.ofScheme ((D ^ (0 + 1)).subscheme)) :
    ∃ c : (n : ℕ) → Stacks.Picard.ofScheme (D ^ (n + 1)).subscheme,
      c 0 = c₀ ∧ Stacks.PuncturedSpectrumPicard.IsCompatiblePullback
        (idealPowerThickeningTower D) c := by
  apply Stacks.PuncturedSpectrumPicard.exists_isCompatiblePullback (idealPowerThickeningTower D) _ c₀
  intro n
  exact thickening_picard_obstruction_zero _ ((idealPowerThickeningTower D).isFirstOrderThickening n)
    (isZero_structureSheaf_of_cartier_projectiveFour k _
      (Stacks.Divisors.isEffectiveCartierDivisor_pow hD (n + 1)) 1 (by decide) (by decide))
    (isZero_structureSheaf_of_cartier_projectiveFour k _
      (Stacks.Divisors.isEffectiveCartierDivisor_pow hD (n + 1 + 1)) 2 (by decide) (by decide))

end FanoThreefolds
