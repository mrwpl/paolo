import DelPezzo.Comparisons
import MMP.AlgebraicGeometry.Intersection.Surface.Symmetry
import StacksFrontier.AlgebraicGeometry.ClosedImmersionCoherentImage.Basic
import StacksFrontier.AlgebraicGeometry.ClosedImmersionEuler.Basic
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.RiemannRoch
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.ProjectiveLineProperties
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierCriterion
import StacksFrontier.AlgebraicGeometry.IdealSheafSequence.Basic
import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatFibreEulerCharacteristicUnconditional
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.AdditivityUnconditional

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProperFlatFibreEulerCharacteristic (eulerSum)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

universe u

namespace DelPezzo

/-- The ideal of a closed projective line in a smooth proper integral surface is
invertible, and its Euler characteristic is one less than that of the structure sheaf.
The coefficient field is arbitrary. -/
theorem exists_lineBundle_euler_add_one_of_closed_projectiveLine {k : Type u} [Field k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s] [Smooth s] [IsIntegral X]
    (hd : topologicalKrullDim X = 2) (j : projectiveLineProj k ⟶ X) [IsClosedImmersion j]
    (hj : j ≫ s = projToSpecCoeff k 1) :
    ∃ (L : X.Modules) (_ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L),
      eulerSum k s (SheafOfModules.unit X.ringCatSheaf) = eulerSum k s L + 1 := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field s)
  letI : IsIntegral (projectiveLineProj k) := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 1
  letI : IsIntegral j.image := Stacks.Chow.isIntegral_image j
  let I := j.ker
  let i := I.subschemeι
  let g := i ≫ s
  let e : I.subscheme ≅ projectiveLineProj k := (asIso j.toImage).symm
  have hg : (asIso j.toImage).hom ≫ g = projToSpecCoeff k 1 :=
    (j.toImage_imageι_assoc s).trans hj
  have he : e.hom ≫ projToSpecCoeff k 1 = g :=
    (congrArg (e.hom ≫ ·) hg.symm).trans ((asIso j.toImage).inv_hom_id_assoc g)
  have hdim := topologicalKrullDim_of_iso_projectiveLine e
  obtain ⟨P, hP⟩ := exists_primeDivisor_of_integralCurve s hd
    (show MMP.Mori.IsCurveIn I from ⟨inferInstanceAs (IsIntegral j.image), hdim⟩)
  have hI : Stacks.Divisors.IsEffectiveCartierDivisor I := hP ▸
    MMP.Threefold.Resolution.isEffectiveCartierDivisor_idealSheaf_of_isSmoothScheme
      ((MMP.Mori.isSmoothScheme_iff s).2 inferInstance) P
  let L := Stacks.Divisors.idealSheafOfModules I
  let Q := (Scheme.Modules.pushforward i).obj (SheafOfModules.unit I.subscheme.ringCatSheaf)
  letI : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L := hI
  letI : L.IsCoherent := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X L
  letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k s
  letI : Q.IsCoherent := ClosedImmersionCoherentImage.isCoherent_pushforward_unit i
  letI : IsProper g := isProper_of_iso_projectiveLine g e he
  letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k g
  letI := isIso_globalSections_of_iso_projectiveLine g e he
  have hline := eulerCharacteristic_unit_eq_one_sub_genus k g hdim.le
  rw [genus_of_iso_projectiveLine g e he] at hline
  have hpush : eulerSum k s Q = 1 := by
    exact (eulerCharacteristic_pushforward_of_isClosedImmersion k i s
      (SheafOfModules.unit I.subscheme.ringCatSheaf)
      (inferInstanceAs (SheafOfModules.IsCoherent (SheafOfModules.unit I.subscheme.ringCatSheaf)))
      (inferInstanceAs (SheafOfModules.IsCoherent Q))).trans (by
        simpa only [Nat.cast_zero, sub_zero] using hline)
  obtain ⟨hzero, hexact⟩ := Stacks.IdealSheafSequence.divisorIdeal_shortExact I
  let S := ShortComplex.mk (Stacks.IdealSheafSequence.divisorIdealMap I)
    (Stacks.IdealSheafSequence.divisorQuotientMap I) hzero
  have h₁ : S.X₁.IsCoherent := inferInstanceAs (SheafOfModules.IsCoherent L)
  have h₂ : S.X₂.IsCoherent := inferInstanceAs (SheafOfModules.IsCoherent (SheafOfModules.unit X.ringCatSheaf))
  have h₃ : S.X₃.IsCoherent := inferInstanceAs (SheafOfModules.IsCoherent Q)
  have hsum : eulerSum k s (SheafOfModules.unit X.ringCatSheaf) =
      eulerSum k s L + eulerSum k s Q :=
    @eulerCharacteristic_add_of_shortExact k _ X s _ S hexact h₁ h₂ h₃
  exact ⟨L, hI, hsum.trans (congrArg (eulerSum k s L + ·) hpush)⟩

end DelPezzo
