module

public import MMP.AlgebraicGeometry.Divisor.SmoothDivisorRestriction
public import MMP.AlgebraicGeometry.MMP.BasepointFree.TieBreakerNonvanishing
public import StacksFrontier.AlgebraicGeometry.CohomologyZeroSections.Basic
import all MMP.AlgebraicGeometry.MMP.BasepointFree.TieBreakerNonvanishing

open CategoryTheory AlgebraicGeometry MMP.Mori
open MMP.FourfoldProofs.Km3aBpfNonvanishingOnDivisorProof

public section

namespace FanoThreefolds.PanelE

/-- Intersecting an effective divisor with a prime outside its components
gives nonnegative coefficients, including along singular intersections. -/
theorem singleTie_restricted_effective {Y : Scheme} [TopologicalSpace.NoetherianSpace Y]
    (S : MMP.Mori.PrimeDivisor Y) (E : Divisor Y) (he : 0 ≤ E) (hs : E.coeff S = 0) :
    0 ≤ E.restrictPrimeDivisor S := by
  intro Q
  change 0 ≤ (E.restrictPrimeDivisor S).coeff Q
  rw [DivisorWithCoeffs.coeff_restrictPrimeDivisor E S hs Q]
  exact Finset.sum_nonneg fun P _ => nsmul_nonneg (he P) _

/-- Adding an effective divisor gives an injection on actual sections on every open. -/
theorem singleTie_sections_subsingleton_of_le {S : Scheme} [IsLocallyNoetherian S] [IsNormal S]
    {U V : Divisor S} (le : U ≤ V) (W : S.Opens)
    (zero : Subsingleton Γ(V.divisorialSheaf, W)) : Subsingleton Γ(U.divisorialSheaf, W) := by
  change Subsingleton (U.divisorialSubmodule W)
  letI : Subsingleton (V.divisorialSubmodule W) := zero
  exact (Submodule.inclusion_injective (Divisor.divisorialSubmodule_mono le W)).subsingleton

/-- The upstairs zero-section result gives both untwisted and rounded zero-section
statements on the chosen smooth component. The twist is its geometric restriction. -/
theorem singleTie_sectionless_restriction_of_effective {k : Type} [Field k] {Y : Scheme.{0}}
    (g : Y ⟶ Spec (.of k)) [AlgebraicGeometry.IsSmoothVariety k g]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (S : MMP.Mori.PrimeDivisor Y) [Smooth (S.idealSheaf.subschemeι ≫ g)]
    [IsLocallyNoetherian S.idealSheaf.subscheme] [IsNormal S.idealSheaf.subscheme]
    [CompactSpace S.idealSheaf.subscheme]
    (P E : Divisor Y) (he : 0 ≤ E) (hs : E.coeff S = 0)
    (U : Divisor S.idealSheaf.subscheme)
    (eU : Nonempty (U.divisorialSheaf ≅ (Scheme.Modules.pullback S.idealSheaf.subschemeι).obj
      P.divisorialSheaf))
    (zero : Subsingleton (cohomologyOverField k (S.idealSheaf.subschemeι ≫ g)
      ((Scheme.Modules.pullback S.idealSheaf.subschemeι).obj (P + E).divisorialSheaf) 0)) :
    Subsingleton Γ((U + E.restrictPrimeDivisor S).divisorialSheaf, ⊤) ∧
      Subsingleton Γ(U.divisorialSheaf, ⊤) := by
  letI : IsNoetherian Y := ⟨⟩
  obtain ⟨_,eE,_⟩ := Divisor.isCartier_restrictPrimeDivisor_of_isSmoothVariety k g S E hs
  obtain ⟨e⟩ := nonempty_divisorialSheaf_add_iso ((isSmoothScheme_iff g).2 inferInstance)
    ((isSmoothScheme_iff _).2 inferInstance) eU eE
  have z := (cohomologyOverFieldZeroEquivSections k (S.idealSheaf.subschemeι ≫ g)
    ((Scheme.Modules.pullback S.idealSheaf.subschemeι).obj (P + E).divisorialSheaf)).subsingleton_congr.mp zero
  have total : Subsingleton Γ((U + E.restrictPrimeDivisor S).divisorialSheaf, ⊤) :=
    ⟨fun x y => (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).1 (z.elim _ _)⟩
  exact ⟨total, singleTie_sections_subsingleton_of_le
    (le_add_of_nonneg_right (singleTie_restricted_effective S E he hs)) ⊤ total⟩

end FanoThreefolds.PanelE
