/- UNCOMPILED supplementary candidate. Generic proper integral genus-one curve point construction; copied from sibling.
Original source: projects/del-pezzo/lean/DelPezzo/CastelnuovoDegreeOnePoint.lean
Original SHA-256: 0fce0bcbeb470f5f04dec298b41c31c452ce107f5382bd3d528f0c35b5c04713
Only imports/namespaces adapted; mathematical proof body unchanged. -/
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.ProjectiveLineCharacterization
import StacksFrontier.AlgebraicGeometry.Curves.LargeDegreeVanishing
import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheafPullback
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.Abhyankar.RegularDivisorExtension
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SectionDegree

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace FanoThreefolds.DegreeOnePreparation

private local instance invertible_structure_presheaf {X : Scheme.{u}} (L : X.Modules)
    [h : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := h

/-- A nonzero section of a line bundle of degree one on a proper integral curve cuts out
a single reduced rational point, scheme-theoretically. Its residue field is the original field. -/
theorem isIso_zeroScheme_of_invertibleCurveDegree_one {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k)) [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (s : L.sections) (hs : s.eval (op ⊤) ≠ 0) (hd : invertibleCurveDegree k f hdim L = 1) :
    IsIso ((zeroScheme X L (s.eval (op ⊤))).subschemeι ≫ f) := by
  letI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    inferInstanceAs (SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L)
  let D := zeroScheme X L (s.eval (op ⊤))
  let p := D.subschemeι ≫ f
  letI : IsFinite p := isFinite_zeroScheme_of_eval_top_ne_zero k f hdim L s hs
  letI : IsAffine D.subscheme := isAffine_of_isAffineHom p
  letI : Algebra k Γ(D.subscheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom.toAlgebra
  have heq := invertibleCurveDegree_eq_finrank_globalSections_zeroScheme_of_dim_le_one
    k f hdim L s hs D rfl
  rw [hd] at heq
  have h1 : Module.finrank k Γ(D.subscheme, ⊤) = 1 := by exact_mod_cast heq.symm
  letI : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop) :=
    isIso_globalSections_of_finrank_eq_one p h1
  letI : IsIso p.appTop := IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (.of k)).inv p.appTop
  have hp : IsIso (p ≫ (Spec (.of k)).toSpecΓ) := by
    rw [Scheme.toSpecΓ_naturality]
    infer_instance
  exact IsIso.of_isIso_comp_right p (Spec (.of k)).toSpecΓ

/-- The unique zero is a regular point on the original curve, even when that curve has
singularities elsewhere. -/
theorem isRegularLocalRing_at_degreeOne_zero {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k)) [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (s : L.sections) (hs : s.eval (op ⊤) ≠ 0) (hd : invertibleCurveDegree k f hdim L = 1)
    (x : X) (hx : x ∈ (zeroScheme X L (s.eval (op ⊤))).support) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  letI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    inferInstanceAs (SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L)
  let D := zeroScheme X L (s.eval (op ⊤))
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : IsIso (D.subschemeι ≫ f) := isIso_zeroScheme_of_invertibleCurveDegree_one f hdim L s hs hd
  have hc : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X L s).mpr
      (isRegularSection_of_eval_top_ne_zero L s hs)
  exact isRegularLocalRing_stalk_of_isEffectiveCartierDivisor_of_stalk D hc x hx
    (isRegularLocalRing_stalk_of_smooth_over_field (D.subschemeι ≫ f) _)

/-- On an integral arithmetic-genus-one curve a degree-one polarization has an actual
section whose entire zero scheme maps isomorphically to the ground field. -/
theorem exists_rational_zero_of_genusOne_degreeOne {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsCurve k f] [IsProper f] (hg : genus f = 1)
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hd : invertibleCurveDegree k f (IsCurve.topologicalKrullDim_eq_one (f := f)).le L = 1) :
    ∃ s : L.sections, s.eval (op ⊤) ≠ 0 ∧
      IsIso ((zeroScheme X L (s.eval (op ⊤))).subschemeι ≫ f) := by
  let hdim := (IsCurve.topologicalKrullDim_eq_one (f := f)).le
  letI : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) :=
    isIso_globalSections_of_invertibleCurveDegree_eq_one f hdim L hd
  have rr := finrank_sub_finrank_eq_invertibleCurveDegree_add_genus k f hdim L
  rw [hd,hg] at rr
  have hpos : 0 < Module.finrank k (cohomologyOverField k f L 0) := by omega
  letI : Nontrivial (cohomologyOverField k f L 0) := Module.nontrivial_of_finrank_pos hpos
  let e := cohomologyOverFieldZeroEquivSections k f L
  letI : Nontrivial Γ(L, ⊤) := e.injective.nontrivial
  obtain ⟨t, ht⟩ := exists_ne (0 : Γ(L, ⊤))
  let s := Stacks.Divisors.sectionsOfTop L t
  have hs : s.eval (op ⊤) ≠ 0 := by
    rw [show s.eval (op ⊤) = t from Stacks.Divisors.sectionsOfTop_eval_top L t]
    exact ht
  exact ⟨s, hs, isIso_zeroScheme_of_invertibleCurveDegree_one f hdim L s hs hd⟩

/-- On an integral arithmetic-genus-one curve every degree-one invertible module is
the actual divisor line bundle of a regular rational point. -/
theorem exists_point_polarization_of_genusOne_degreeOne {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsCurve k f] [IsProper f] (hg : genus f = 1)
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hd : invertibleCurveDegree k f (IsCurve.topologicalKrullDim_eq_one (f := f)).le L = 1) :
    ∃ (p : Spec (.of k) ⟶ X) (_ : p ≫ f = 𝟙 _)
      (hc : IsClosed ({p (IsLocalRing.closedPoint k)} : Set X)),
      let x := p (IsLocalRing.closedPoint k)
      let I := Scheme.IdealSheafData.vanishingIdeal (⟨{x}, hc⟩ : Closeds X)
      Stacks.Divisors.IsEffectiveCartierDivisor I ∧ IsRegularLocalRing (X.presheaf.stalk x) ∧
        Nonempty (L ≅ Stacks.Divisors.modulesInvertibleSheaf I) := by
  obtain ⟨s, hs, hi⟩ := exists_rational_zero_of_genusOne_degreeOne f hg L hd
  letI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    inferInstanceAs (SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L)
  let D := zeroScheme X L (s.eval (op ⊤))
  let g := D.subschemeι ≫ f
  letI : IsIso g := hi
  let p := inv g ≫ D.subschemeι
  have hp : p ≫ f = 𝟙 _ := by change (inv g ≫ D.subschemeι) ≫ f = _; rw [Category.assoc]; exact IsIso.inv_hom_id g
  let x := p (IsLocalRing.closedPoint k)
  let y := inv g (IsLocalRing.closedPoint k)
  letI : Nonempty D.subscheme := ⟨y⟩
  have hsy : D.subschemeι y = x := rfl
  have heq : (D.support : Set X) = {x} := by
    rw [← D.range_subschemeι]
    apply Set.range_eq_singleton
    intro b
    have hy : b = y := g.isOpenEmbedding.injective (Subsingleton.elim _ _)
    exact (congrArg D.subschemeι hy).trans hsy
  have hc : IsClosed ({x} : Set X) := heq ▸ D.support.isClosed
  have hx : x ∈ D.support := by
    change x ∈ (D.support : Set X)
    rw [heq]
    exact Set.mem_singleton x
  letI : IsReduced D.subscheme := isReduced_of_isOpenImmersion g
  have hI : D = Scheme.IdealSheafData.vanishingIdeal (⟨{x}, hc⟩ : Closeds X) :=
    D.eq_vanishingIdeal_of_isReduced_subscheme _ (SetLike.coe_injective heq)
  have hreg := isRegularSection_of_eval_top_ne_zero L s hs
  refine ⟨p, hp, hc, ?_, isRegularLocalRing_at_degreeOne_zero f _ L s hs hd x hx, ?_⟩
  · exact hI ▸ (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X L s).mpr hreg
  · exact ⟨invertibleSheafIsoZeroSchemeOfIsRegularSection L s hreg ≪≫
      eqToIso (congrArg Stacks.Divisors.modulesInvertibleSheaf hI)⟩

end FanoThreefolds.DegreeOnePreparation
