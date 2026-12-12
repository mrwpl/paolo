import DelPezzo.CastelnuovoIncidence
import StacksFrontier.AlgebraicGeometry.Divisors.RegularImmersion.LocallyPrincipalFibre
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeProperties
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StalkEquivalence.FieldFiber
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.ResidueFieldMap
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.PointwiseOpenLocus
import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.OverAField

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Stacks.Divisors

universe u

namespace DelPezzo

noncomputable section

/-- A proper locally finitely presented family of locally principal closed subschemes
in a flat ambient family is flat over a neighbourhood of every Cartier fibre. -/
theorem exists_mem_open_flat_of_cartierFibre {A B : Scheme.{u}} (f : A ⟶ B)
    [Flat f] [LocallyOfFinitePresentation f] (Z : A.IdealSheafData)
    (hZ : IsLocallyPrincipal Z) [IsProper (Z.subschemeι ≫ f)]
    [LocallyOfFinitePresentation (Z.subschemeι ≫ f)] (b : B)
    (hC : IsEffectiveCartierDivisor (Z.comap (f.fiberι b))) :
    ∃ U : B.Opens, b ∈ U ∧ Flat ((Z.subschemeι ≫ f) ∣_ U) := by
  let q := Z.subschemeι ≫ f
  let G : Z.subscheme.Opens :=
    ⟨{z | IsFlatAt q.toLRSHom.toShHom z}, isOpen_setOf_isFlatAt q⟩
  let U : B.Opens :=
    ⟨(q '' (G : Set Z.subscheme)ᶜ)ᶜ, (q.isClosedMap _ G.2.isClosed_compl).isOpen_compl⟩
  have hgood (z : Z.subscheme) (hz : q z = b) : z ∈ G := by
    let x := Z.subschemeι z
    have hfib : IsEffectiveCartierDivisor (Z.comap (f.fiberι (f x))) := by
      have hx : f x = b := hz
      rw [hx]
      exact hC
    obtain ⟨W, hW, V, hV, hVW, hxV, a, _, ha, hf⟩ :=
      exists_affineOpen_isRegular_ideal_eq_span_of_fibre f Z x z.2 (hZ x)
        ⟨⊤, trivial, isPullbackDefined_of_flat (⊤ : (f.fiber (f x)).Opens).ι _ hfib⟩
    let O := Z.subschemeι ⁻¹ᵁ V
    letI : Flat (q.resLE W O (fun _ hw => hVW hw)) :=
      flat_resLE_subschemeι_of_ideal_eq_span f Z hW hV hVW a ha hf
    have hflat : Flat (O.ι ≫ q) := by
      rw [← Scheme.Hom.resLE_comp_ι q (fun _ hw => hVW hw)]
      infer_instance
    let o : O := ⟨z, hxV⟩
    have ho := (Flat.iff_flat_stalkMap _).mp hflat o
    have hcomp : ((O.ι ≫ q).stalkMap o).hom = (q.stalkMap (O.ι o) ≫ O.ι.stalkMap o).hom :=
      congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkMap_comp O.ι q o)
    rw [hcomp] at ho
    letI : IsIso (O.ι.stalkMap o) :=
      (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion O.ι)).2 o
    exact (RingHom.Flat.respectsIso.cancel_right_isIso (q.stalkMap (O.ι o))
      (O.ι.stalkMap o)).mp ho
  refine ⟨U, ?_, ?_⟩
  · rintro ⟨z, hbad, hz⟩
    exact hbad (hgood z hz)
  · have hf : Flat ((q ⁻¹ᵁ U).ι ≫ q) := flat_of_subset_setOf_isFlatAt q _ (by
      intro z hz
      change q z ∉ q '' (G : Set Z.subscheme)ᶜ at hz
      by_contra hbad
      exact hz ⟨z, hbad, rfl⟩)
    have hcomp : Flat (q ∣_ U ≫ U.ι) := by rwa [morphismRestrict_ι]
    exact (MorphismProperty.IsStableUnderBaseChange.hasOfPostcompProperty_monomorphisms
      (P := @Flat)).of_postcomp _ U.ι (inferInstanceAs (Mono U.ι)) hcomp

/-- The Cartier property read on an actual pullback along a rational section is the
Cartier property of the residue-field fibre. The rational point identifies its residue
field with the original field. -/
theorem cartierFibre_of_cartesian_rationalSection {k : Type u} [Field k] {A B T : Scheme.{u}}
    (p : B ⟶ Spec (.of k)) (t : Spec (.of k) ⟶ B) (ht : t ≫ p = 𝟙 _)
    (f : A ⟶ B) (j : T ⟶ A) (g : T ⟶ Spec (.of k)) (pb : IsPullback j g f t)
    (Z : A.IdealSheafData) (hZ : IsEffectiveCartierDivisor (Z.comap j)) :
    IsEffectiveCartierDivisor (Z.comap (f.fiberι (t (IsLocalRing.closedPoint k)))) := by
  let s := IsLocalRing.closedPoint k
  letI : IsClosedImmersion t := isClosedImmersion_of_comp_eq_id p t ht
  letI : IsIso (t.residueFieldMap s) := isIso_residueFieldMap_of_isPreimmersion t s
  let a : g.fiber s ⟶ f.fiber (t s) := pullback.map _ _ _ _ j
    (Spec.map (t.residueFieldMap s)) t pb.w.symm (t.SpecMap_residueFieldMap_fromSpecResidueField s).symm
  letI : IsIso a := (isPullback_fiberToSpecResidueField_of_isPullback pb s).isIso_fst_of_isIso
  letI : IsIso (g.fiberι s) := isIso_fiberι_of_isIso_fromSpecResidueField g s
    (isIso_fromSpecResidueField_of_field k s)
  let v := inv a ≫ g.fiberι s
  have ha : a ≫ f.fiberι (t s) = g.fiberι s ≫ j := pullback.lift_fst _ _ _
  have hv : v ≫ j = f.fiberι (t s) := by
    rw [show v = inv a ≫ g.fiberι s from rfl, Category.assoc, ← ha, IsIso.inv_hom_id_assoc]
  rw [← hv, Scheme.IdealSheafData.comap_comp]
  exact isPullbackDefined_of_flat v (Z.comap j) hZ

/-- The affine pencil formed from the canonical section of an effective Cartier divisor
on a proper smooth scheme is flat over an open neighbourhood of zero in its parameter
line. Only its distinguished member is used in this construction. -/
theorem exists_zero_mem_open_flat_affinePencil {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [Smooth sX] [IsProper sX] (D : X.IdealSheafData)
    [IsEffectiveCartierDivisor D] (t : Γ(modulesInvertibleSheaf D, ⊤)) :
    let B := AffineSpace (ULift.{u} Unit) (Spec (.of k))
    let Z := affinePencilIncidence (modulesInvertibleSheaf D) (canonicalSection D) t
    let q := Z.subschemeι ≫ AffineSpace.map (ULift.{u} Unit) sX
    let z := AffineSpace.homOfVector (𝟙 (Spec (.of k))) (fun _ : ULift.{u} Unit => 0)
    ∃ U : B.Opens, z (IsLocalRing.closedPoint k) ∈ U ∧ Flat (q ∣_ U) := by
  intro B Z q z
  let I := ULift.{u} Unit
  let f := AffineSpace.map I sX
  let j := AffineSpace.homOfVector (𝟙 X) (fun _ : I => 0)
  let p : B ⟶ Spec (.of k) := B ↘ Spec (.of k)
  letI : Flat f := MorphismProperty.of_isPullback (P := @Flat) (AffineSpace.isPullback_map sX).flip
    inferInstance
  letI : LocallyOfFinitePresentation f := MorphismProperty.of_isPullback
    (P := @LocallyOfFinitePresentation) (AffineSpace.isPullback_map sX).flip inferInstance
  letI : IsProper f := MorphismProperty.of_isPullback (P := @IsProper)
    (AffineSpace.isPullback_map sX).flip inferInstance
  letI : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian p
  letI : IsProper (Z.subschemeι ≫ f) := inferInstance
  letI : LocallyOfFinitePresentation (Z.subschemeι ≫ f) :=
    (@LocallyOfFinitePresentation.iff_locallyOfFiniteType _ B (Z.subschemeι ≫ f)
      (inferInstance : IsLocallyNoetherian B)).2 IsProper.toLocallyOfFiniteType
  have hC : IsEffectiveCartierDivisor (Z.comap j) := by
    have heq : Z.comap j = D := by
      refine (affinePencilIncidence_comap (modulesInvertibleSheaf D) (canonicalSection D) t
        (0 : Γ(X, ⊤))).trans ?_
      refine (congrArg (AlgebraicGeometry.zeroScheme X (modulesInvertibleSheaf D)) ?_).trans
        (zeroScheme_canonicalSection' D)
      exact (congrArg (canonicalSection D + ·) (zero_smul (Γ(X, ⊤)) t)).trans (add_zero _)
    rw [heq]
    infer_instance
  exact exists_mem_open_flat_of_cartierFibre f Z (AlgebraicGeometry.isLocallyPrincipal_zeroScheme _ _ _) _
    (cartierFibre_of_cartesian_rationalSection p z (AffineSpace.homOfVector_over _ _) f j sX
      (isPullback_affineLine_zeroSection sX) Z hC)

end

end DelPezzo
