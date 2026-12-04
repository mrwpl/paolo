import DelPezzo.RationalityProposal
import DelPezzo.Cohomology
import DelPezzo.BicanonicalVanishing

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori

universe u

namespace DelPezzo

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))

/-- The conclusion means an actual isomorphism of dense opens commuting
with the two maps to Spec k. No parametrisation is an input. -/
theorem birationalOver_plane_iff_partialIso :
    Scheme.BirationalOver sX (Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff k 2) ↔
      ∃ e : X.PartialIso (Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading k 2)),
        e.iso.hom ≫ e.target.ι ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff k 2 =
          e.source.ι ≫ sX := Iff.rfl

section Canonical

variable [MMP.Mori.IsVariety k sX] [IsProper sX]
variable [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]

/-- On a general smooth surface the actual canonical tensor square is
O(2K) for every canonical Cartier representative; no ampleness is assumed. -/
theorem bicanonicalBundle_iso_twice_canonical (hsm : IsSmoothScheme sX)
    (K : Divisor X) (hK : K.IsCanonicalDivisor sX 2) (hc : K.IsCartier) :
    Nonempty (bicanonicalBundle sX ≅ ((2 : ℤ) • K).divisorialSheaf) := by
  simpa only [two_smul ℤ K] using bicanonicalBundle_iso_divisorialSheaf sX hsm hK hc

/-- The two genuine section-space hypotheses are equivalent, including
singular effective divisors: this is a sheaf isomorphism, not a finrank proxy. -/
theorem bicanonical_sections_iff_twice_canonical (hsm : IsSmoothScheme sX)
    (K : Divisor X) (hK : K.IsCanonicalDivisor sX 2) (hc : K.IsCartier) :
    Subsingleton ((bicanonicalBundle sX).val.obj (Opposite.op (⊤ : X.Opens))) ↔
      Subsingleton ((((2 : ℤ) • K).divisorialSheaf).val.obj
        (Opposite.op (⊤ : X.Opens))) := by
  obtain ⟨e⟩ := bicanonicalBundle_iso_twice_canonical sX hsm K hK hc
  exact sections_subsingleton_iff_of_iso e

end Canonical

/-- CONDITIONAL reduction only. The general Castelnuovo criterion is an
explicit parameter, not proved or installed as an axiom. This adapter uses
the verified all-u del Pezzo vanishings but does not prove rationality. -/
theorem rationality_of_castelnuovoCriterion
    (hcriterion : CastelnuovoCriterionStatement.{u}) : RationalityStatement.{u} := by
  intro k _ _ _ X sX hX
  letI : AlgebraicGeometry.IsProjectiveVariety k sX := hX.1
  letI : MMP.Mori.IsVariety k sX :=
    ((MMP.Mori.isProjectiveVariety_iff k sX).1 hX.1).1
  letI : Smooth sX := hX.2.1
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field sX)
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  intro hamp
  exact hcriterion k X sX hX
    ((cohomologyStatement_proved k X sX hX hamp).1 1 (by decide))
    (bicanonicalVanishingStatement_proved k X sX hX hamp)

end DelPezzo
