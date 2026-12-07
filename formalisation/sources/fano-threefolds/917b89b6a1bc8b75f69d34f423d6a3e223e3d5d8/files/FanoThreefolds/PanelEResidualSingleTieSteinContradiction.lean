import FanoThreefolds.PanelEResidualSingleTieNumericalSections
import FanoThreefolds.PanelEResidualSingleTieRestrictedEffective
import FanoThreefolds.PanelEResidualSteinCurveEffectiveReplacement
import StacksFrontier.AlgebraicGeometry.Duality.CohomologyHypercohomology
import MMP.AlgebraicGeometry.Intersection.Nef

open AlgebraicGeometry CategoryTheory MMP.Mori
open scoped Stacks.SmallDerivedModel

namespace FanoThreefolds.PanelE

/-- On the smooth component over its Stein curve, acyclicity of all numerically
trivial replacements of the restricted polarization rules out sectionlessness after
adding the effective round-up. -/
theorem singleTie_stein_curve_contradiction
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {S C : Scheme.{0}}
    (s : S ⟶ Spec (.of k)) [AlgebraicGeometry.IsProjectiveVariety k s]
    [AlgebraicGeometry.IsSmoothVariety k s] [IsLocallyNoetherian S] [IsNormal S] [IsProper s]
    (p : C ⟶ Spec (.of k)) [IsProper p] [AlgebraicGeometry.IsCurve k p] (h : S ⟶ C) [IsIso h.c]
    (triangle : h ≫ p = s) (dc : topologicalKrullDim C = 1)
    (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L] (amp : Scheme.Modules.IsAmple C L)
    (U R : Divisor S) (effective : 0 ≤ R)
    (e : U.divisorialSheaf ≅ (Scheme.Modules.pullback h).obj L)
    (none : Subsingleton Γ((U + R).divisorialSheaf, ⊤))
    (van : ∀ T : Divisor S, ((Divisor.toQDivisor T) - (Divisor.toQDivisor U)).IsNef k s →
      ∀ i : ℤ, 0 < i → Subsingleton (Stacks.Duality.derivedCohomologyOverField s
        ((DerivedCategory.singleFunctor S.Modules 0).obj (T + R).divisorialSheaf) i)) : False := by
  obtain ⟨T, _, nonzero, compare, nef⟩ := steinCurve_exists_sectionful_numerical_replacement
    s p h triangle dc.le L amp U e
  have smoothS : IsSmoothScheme s := (isSmoothScheme_iff s).2 inferInstance
  letI : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
  have coherent (B : Divisor S) : B.divisorialSheaf.IsCoherent := by
    letI : AlgebraicGeometry.SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 B.divisorialSheaf :=
      (MMP.Fourfold.isCartier_of_isSmoothScheme smoothS B).isInvertibleModule_divisorialSheaf
    exact AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s _
  letI := coherent (U + R)
  letI := coherent (T + R)
  have acyclic (B : Divisor S) (bn : ((Divisor.toQDivisor B) - (Divisor.toQDivisor U)).IsNef k s)
      (i : ℕ) (hi : 0 < i) : Subsingleton (cohomologyOverField k s (B + R).divisorialSheaf i) :=
    (Stacks.Duality.cohomologyOverFieldLinearEquivDerivedCohomologyOverField k s _ i).toEquiv.subsingleton_congr.mpr
      (van B bn i (by exact_mod_cast hi))
  have nef0 : ((Divisor.toQDivisor U) - (Divisor.toQDivisor U)).IsNef k s := by
    rw [sub_self]
    obtain ⟨cart, degreeZero⟩ := (QDivisor.isNumericallyTrivial_iff (k := k) (sX := s) (0 : QDivisor S)).mp
      (QDivisor.NumericallyEquivalent.refl (k := k) (sX := s) QDivisor.isQCartier_zero)
    exact ⟨cart, fun C i _ _ _ dim => (degreeZero C i dim).ge⟩
  have equivalent : (Divisor.toQDivisor (U + R)).NumericallyEquivalent k s (Divisor.toQDivisor (T + R)) := by
    simpa only [add_comm R U, add_comm R T] using (compare R).symm
  have allZero := singleTie_sections_subsingleton_of_numericallyEquivalent s smoothS
    (U + R) (T + R) equivalent (acyclic U nef0) (acyclic T nef) none
  have sub := singleTie_sections_subsingleton_of_le (le_add_of_nonneg_right effective :
    T ≤ T + R) ⊤ allZero
  obtain ⟨⟨x, y, ne⟩⟩ := nonzero
  exact ne (sub.elim x y)

end FanoThreefolds.PanelE
