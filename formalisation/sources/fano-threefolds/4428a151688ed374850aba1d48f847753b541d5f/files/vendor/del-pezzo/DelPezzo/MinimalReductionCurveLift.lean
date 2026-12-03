import DelPezzo.MinimalReductionProposal
import MMP.AlgebraicGeometry.Resolution.Surface.PointBlowup
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.AlgClosedField
import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.EmbeddedResolution.CurveResolution

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Threefold.Resolution

universe u

namespace DelPezzo.CastelnuovoSurface

/-- A map from a regular integral curve to the contracted surface lifts to
the source if the inverse image of the centre has proper support. In the
remaining case it factors, over the ground field, through the rational centre. -/
theorem pointBlowdown_lift_curve_or_factor_point
    {k : Type u} [Field k] [IsAlgClosed k] (A B : CastelnuovoSurface k)
    (D : A.X.IdealSheafData) (π : A.X ⟶ B.X) (hπ : IsPointBlowdown A.s B.s D π)
    (T : Scheme.{u}) [IsNoetherian T] [IsIntegral T]
    (hdim : topologicalKrullDim T ≤ 1) (hreg : IsRegular T) (f : T ⟶ B.X) :
    (∃ g : T ⟶ A.X, g ≫ π = f) ∨
      (∃ t : Spec (.of k) ⟶ B.X, f = (f ≫ B.s) ≫ t ∧ t ≫ B.s = 𝟙 _) := by
  letI : AlgebraicGeometry.IsProjectiveVariety k B.s := B.surface.1
  obtain ⟨y, hy, _, _, ⟨e, he, _⟩, _⟩ := hπ.2.2.2.2
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨{y}, hy⟩ : Closeds B.X)
  by_cases hfull : ((I.comap f).support : Set T) = Set.univ
  · right
    have hrange : Set.range f ⊆ (I.support : Set B.X) := by
      rintro _ ⟨z, rfl⟩
      have hz : z ∈ ((I.comap f).support : Set T) := hfull ▸ Set.mem_univ z
      rwa [Scheme.IdealSheafData.support_comap] at hz
    obtain ⟨c, hc⟩ := (I.exists_lift_subschemeι_iff_range_subset_support f).2 hrange
    let s := I.subschemeι ≫ B.s
    letI : IsIso s := isIso_subschemeι_vanishingIdeal_singleton_comp B.s hy
    have hcf : f ≫ B.s = c ≫ s := by rw [← hc, Category.assoc]
    refine ⟨inv s ≫ I.subschemeι, ?_, ?_⟩
    · rw [hcf, Category.assoc, IsIso.hom_inv_id_assoc, hc]
    · rw [Category.assoc]
      exact IsIso.inv_hom_id s
  · left
    obtain ⟨_, ⟨hterminal⟩⟩ := Stacks.Blowup.isTerminal_blowUp I
    have hcart := isEffectiveCartierDivisor_of_isRegular_of_support_ne_univ
      hdim hreg (I.comap f) hfull
    let test : Stacks.Blowup.CartierOver I := ⟨Over.mk f, hcart⟩
    let q : T ⟶ blowUp I := (hterminal.from test).hom.left
    have hq : q ≫ blowUpToBase I = f := (hterminal.from test).hom.w
    refine ⟨q ≫ e.inv, ?_⟩
    rw [Category.assoc, ← he, e.inv_hom_id_assoc, hq]

/-- Every test curve lifts through the point blowdown. A curve mapping into
the centre lifts through a rational point of the exceptional fibre. -/
theorem pointBlowdown_lift_curve
    {k : Type u} [Field k] [IsAlgClosed k] (A B : CastelnuovoSurface k)
    (D : A.X.IdealSheafData) (π : A.X ⟶ B.X) (hπ : IsPointBlowdown A.s B.s D π)
    (T : Scheme.{u}) [IsNoetherian T] [IsIntegral T]
    (hdim : topologicalKrullDim T ≤ 1) (hreg : IsRegular T) (f : T ⟶ B.X) :
    ∃ g : T ⟶ A.X, g ≫ π = f := by
  rcases A.pointBlowdown_lift_curve_or_factor_point B D π hπ T hdim hreg f with hlift | hpoint
  · exact hlift
  · obtain ⟨t, hf, ht⟩ := hpoint
    letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
    letI : AlgebraicGeometry.IsProjectiveVariety k B.s := B.surface.1
    letI : IsProper π := (show IsProjective π from hπ.2.1).isProper
    letI : IsDominant π := MMP.Mori.IsBirationalMorphism.isDominant hπ.2.2.1
    letI : Surjective π := surjective_of_isDominant_of_isClosed_range π π.isClosedMap.isClosed_range
    obtain ⟨x, _, hx⟩ := exists_comp_eq_of_surjective_of_isAlgClosed A.s B.s π hπ.1 t ht
    exact ⟨(f ≫ B.s) ≫ x, by rw [Category.assoc, hx, ← hf]⟩

end DelPezzo.CastelnuovoSurface
