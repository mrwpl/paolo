import Negativity.NegativityReductionOpenSection
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-! A separated map from an integral scheme is an isomorphism above the
image of any nonempty open on which it is an open immersion. The inverse
over that image is a closed section, so density forces the whole preimage
to be the section. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set

namespace Negativity

universe u

theorem isIso_morphismRestrict_to_opensRange_of_openImmersion_on_open
    {Y X : Scheme.{u}} [IsIntegral Y]
    (f : Y ⟶ X) [IsSeparated f]
    (Q : Y.Opens) [Nonempty Q]
    [IsOpenImmersion (Q.ι ≫ f)] :
    IsIso (f ∣_ (Q.ι ≫ f).opensRange) := by
  let q : Q.toScheme ⟶ X := Q.ι ≫ f
  let V : X.Opens := q.opensRange
  let W : Y.Opens := f ⁻¹ᵁ V
  have hQW : Q ≤ W := by
    intro y hy
    change f.base y ∈ V
    exact ⟨⟨y, hy⟩, rfl⟩
  let i : Q.toScheme ⟶ W.toScheme := Y.homOfLE hQW
  let g : W.toScheme ⟶ V.toScheme := f ∣_ V
  have hcomp : i ≫ g = q.isoOpensRange.hom := by
    rw [← cancel_mono V.ι]
    change Y.homOfLE hQW ≫ (f ∣_ V) ≫ V.ι =
      q.isoOpensRange.hom ≫ V.ι
    calc
      Y.homOfLE hQW ≫ (f ∣_ V) ≫ V.ι =
          Y.homOfLE hQW ≫ (W.ι ≫ f) := by
            rw [morphismRestrict_ι]
      _ = Q.ι ≫ f := by
        rw [← Category.assoc, Scheme.homOfLE_ι]
      _ = q.isoOpensRange.hom ≫ V.ι := by
        change q = q.isoOpensRange.hom ≫ q.opensRange.ι
        exact (q.isoOpensRange_hom_ι).symm
  letI : IsIso (i ≫ g) := hcomp ▸ inferInstance
  haveI : Nonempty W := ⟨⟨(Nonempty.some ‹Nonempty Q›).1,
    hQW (Nonempty.some ‹Nonempty Q›).2⟩⟩
  letI : IsIntegral W.toScheme :=
    isIntegral_of_isOpenImmersion W.ι
  haveI : IsClosedImmersion i := IsClosedImmersion.of_comp i g
  have hclosed : IsClosed (Set.range i) := i.isClosedEmbedding.isClosed_range
  have hopen : IsOpen (Set.range i) := i.isOpenEmbedding.isOpen_range
  have hne : (Set.range i).Nonempty :=
    ⟨i (Nonempty.some ‹Nonempty Q›), ⟨_, rfl⟩⟩
  have hrange : Set.range i = Set.univ := by
    calc
      Set.range i = closure (Set.range i) := hclosed.closure_eq.symm
      _ = Set.univ := dense_iff_closure_eq.mp (hopen.dense hne)
  haveI : IsIso i :=
    (isIso_iff_isOpenImmersion_and_surjective i).mpr
      ⟨inferInstance, ⟨by
        intro w
        have hw : w ∈ Set.range i := by rw [hrange]; trivial
        exact hw⟩⟩
  exact IsIso.of_isIso_comp_left i g

end Negativity
