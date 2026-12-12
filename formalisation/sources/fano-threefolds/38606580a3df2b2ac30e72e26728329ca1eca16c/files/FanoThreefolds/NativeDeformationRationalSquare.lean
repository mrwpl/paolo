import FanoThreefolds.NativeDeformationClosedPicard

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Cohomology.FormalFunctions (baseIdealSheaf)
universe u
namespace FanoThreefolds.PanelF.Claude20261208

/-- For the supplied residue field presentation, keep the actual inclusion
and the kernel and range comparisons on the original square. -/
theorem kernel_range_of_rational_square {A k : Type u} [CommRing A] [Field k]
    (a : A →+* k) (ha : Function.Surjective a) [(RingHom.ker a).IsMaximal]
    {Y Z : Scheme.{u}} (g : Y ⟶ Spec (.of A)) (i : Z ⟶ Y)
    (z : Z ⟶ Spec (.of k)) (sq : IsPullback i z g (Spec.map (CommRingCat.ofHom a))) :
    IsClosedImmersion i ∧ i.ker = baseIdealSheaf A (RingHom.ker a) g ∧
      ∀ y : Y, (g.base y).asIdeal = RingHom.ker a → y ∈ Set.range i.base := by
  let m := RingHom.ker a
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))
  let E : (A ⧸ m) ≃+* k := RingHom.quotientKerEquivOfSurjective ha
  let r := CommRingCat.ofHom E.toRingHom
  letI : IsIso r := (ConcreteCategory.isIso_iff_bijective r).2 E.bijective
  let e := asIso (Spec.map r)
  have tri : e.hom ≫ q = Spec.map (CommRingCat.ofHom a) := by
    change Spec.map r ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m)) = _
    rw [← Spec.map_comp]
    rfl
  have sq' : IsPullback i (z ≫ e.hom) g q :=
    sq.of_iso (.refl _) (.refl _) e (.refl _)
      (by simp) (by simp) (by simp) (by simpa using tri.symm)
  exact kernel_range_of_residue_square m g i (z ≫ e.hom) sq'

end FanoThreefolds.PanelF.Claude20261208
