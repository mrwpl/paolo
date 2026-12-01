import DelPezzo.ExceptionalClassProposal
import DelPezzo.CanonicalNegativeProposal
import MMP.AlgebraicGeometry.Divisor.DivisorialSheafIso
import MMP.AlgebraicGeometry.Resolution.Surface.NegativeDefinite.LogDiscrepancyVector

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori (Divisor)

universe u
namespace DelPezzo

section Classes

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
variable [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
variable (sm : MMP.Mori.IsSmoothScheme s)

/-- A divisor represents a specified Picard class exactly when its divisorial
sheaf is isomorphic to the invertible sheaf representing that class. -/
theorem surfaceDivisorClass_eq_iff_iso_rep (F : Divisor X) (L : Stacks.Picard.ofScheme X) :
    surfaceDivisorClass s sm F = L ↔ Nonempty (F.divisorialSheaf ≅ picardRep L) := by
  let hF := (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm F).isInvertibleModule_divisorialSheaf
  have iffIso := Scheme.picardClass_eq_iff X F.divisorialSheaf (picardRep L) hF (isInvertible_picardRep L)
  exact ⟨fun h => iffIso.mp (h.trans (picardClass_picardRep L).symm),
    fun e => (iffIso.mpr e).trans (picardClass_picardRep L)⟩

/-- Every member of the full Picard group of the smooth integral scheme is
represented by the divisorial sheaf of an integral Weil divisor. -/
theorem surfaceDivisorClass_surjective [IsIntegral X] :
    Function.Surjective (surfaceDivisorClass s sm) := by
  intro L
  obtain ⟨F, e⟩ := MMP.Mori.exists_divisorialSheaf_iso_of_isInvertible (picardRep L)
  exact ⟨F, (surfaceDivisorClass_eq_iff_iso_rep s sm F L).2 e⟩

/-- Equality of the two actual Picard classes is linear equivalence of the divisors. -/
theorem surfaceDivisorClass_eq_iff_linearlyEquivalent [IsIntegral X] (F G : Divisor X) :
    surfaceDivisorClass s sm F = surfaceDivisorClass s sm G ↔ F.LinearlyEquivalent G := by
  let cart := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm
  have iffIso := Scheme.picardClass_eq_iff X F.divisorialSheaf G.divisorialSheaf
    (cart F).isInvertibleModule_divisorialSheaf (cart G).isInvertibleModule_divisorialSheaf
  constructor
  · intro h
    obtain ⟨e⟩ := iffIso.mp h
    exact MMP.Flips.linearlyEquivalent_of_divisorialSheaf_iso e
  · intro h
    exact iffIso.mpr ⟨h.divisorialSheafIso⟩

/-- All canonical Weil representatives give the Picard class of the actual
second exterior power of relative differentials over the ground field. -/
theorem surfaceDivisorClass_canonical [MMP.Mori.IsVariety k s] [IsProper s]
    (hd : topologicalKrullDim X = 2) {K : Divisor X} (hK : K.IsCanonicalDivisor s 2) :
    surfaceDivisorClass s sm K = surfaceCanonicalClass s sm hd :=
  (Scheme.picardClass_eq_iff X K.divisorialSheaf (canonicalBundle s)
    (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm K).isInvertibleModule_divisorialSheaf
    (canonicalBundle_invertible s sm hd)).2 (canonicalDivisor_global_iso s sm hK)

end Classes

namespace CastelnuovoSurface

/-- The native Picard intersection of divisorial classes agrees with the
integer pairing of the chosen divisors. -/
theorem surfacePicardForm_divisors {k : Type u} [Field k] (A : CastelnuovoSurface k)
    [IsProjectiveVariety k A.s] [IsLocallyNoetherian A.X] [IsNormal A.X] [CompactSpace A.X]
    (D E : Divisor A.X) :
    let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
    surfacePicardForm A.s A.surface.2.2.le (surfaceDivisorClass A.s sm D)
      (surfaceDivisorClass A.s sm E) = A.divisorPair D E := by
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let cart := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm
  letI := (cart D).isInvertibleModule_divisorialSheaf
  letI := (cart E).isInvertibleModule_divisorialSheaf
  exact surfacePicardForm_picardClass A.s A.surface.2.2.le D.divisorialSheaf E.divisorialSheaf

end CastelnuovoSurface
end DelPezzo
