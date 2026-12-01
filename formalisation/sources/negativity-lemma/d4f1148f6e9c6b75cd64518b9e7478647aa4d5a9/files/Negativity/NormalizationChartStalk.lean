import Negativity.NormalizationAffineIntegrallyClosed
import Negativity.IntegrallyClosedStalk

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem normalizationChart_stalk_integrallyClosed
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (y : ((genericToScheme C).normalizationOpenCover.X ⟨U, hU⟩)) :
    IsIntegrallyClosed
      (((genericToScheme C).normalizationOpenCover.X ⟨U, hU⟩).presheaf.stalk y) := by
  let R := (genericToScheme C).normalizationDiagram.obj (.op U)
  letI : IsDomain R := normalizationDiagram_isDomain C U hU
  letI : IsIntegrallyClosed R := normalizationDiagram_isIntegrallyClosed C U hU
  let y' : Spec R := y
  change IsIntegrallyClosed ((Spec R).presheaf.stalk y')
  letI : IsIntegrallyClosed Γ(Spec R, ⊤) :=
    IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  exact integrallyClosed_stalk_of_affineOpen (Spec R) ⊤
    (isAffineOpen_top (Spec R)) y' (by trivial)

/-- Every stalk of the intrinsic normalization is integrally closed, without
assuming finite normalization or a perfect base field. -/
theorem normalizeScheme_stalk_integrallyClosed
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (x : normalizeScheme C) :
    IsIntegrallyClosed ((normalizeScheme C).presheaf.stalk x) := by
  let f := genericToScheme C
  obtain ⟨i, y, rfl⟩ := f.normalizationOpenCover.exists_eq x
  rcases i with ⟨U, hU⟩
  letI : IsOpenImmersion (f.normalizationOpenCover.f ⟨U, hU⟩) :=
    f.normalizationOpenCover.map_prop ⟨U, hU⟩
  haveI : Nonempty U := by
    refine ⟨⟨f.fromNormalization ((f.normalizationOpenCover.f ⟨U, hU⟩) y), ?_⟩⟩
    have hy : (f.normalizationOpenCover.f ⟨U, hU⟩) y ∈
        (f.normalizationOpenCover.f ⟨U, hU⟩).opensRange := by simp
    change (f.normalizationOpenCover.f ⟨U, hU⟩) y ∈
      f.fromNormalization ⁻¹ᵁ U
    rw [f.fromNormalization_preimage ⟨U, hU⟩]
    exact hy
  have hy := normalizationChart_stalk_integrallyClosed C U hU y
  exact IsIntegrallyClosed.of_equiv
    ((asIso ((f.normalizationOpenCover.f ⟨U, hU⟩).stalkMap y)).symm.commRingCatIsoToRingEquiv)

end Negativity
