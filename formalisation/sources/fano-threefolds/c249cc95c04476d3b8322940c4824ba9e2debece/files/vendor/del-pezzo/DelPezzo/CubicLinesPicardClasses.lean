import DelPezzo.ExceptionalClassPicard
import DelPezzo.ContractionIso

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori (Divisor)

universe u

namespace DelPezzo.CubicPicard

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

/-- The native Picard intersection form with properness supplied by the surface. -/
noncomputable abbrev form (s : X ⟶ Spec (.of k)) (h : IsSmoothProjectiveIntegralSurface s) :
    Stacks.Picard.ofScheme X →+ Stacks.Picard.ofScheme X →+ ℤ :=
  letI : IsProper s := isProper_of_isProjectiveMorphism _ h.1.isProjective
  surfacePicardForm s h.2.2.le

/-- The native class of the relative canonical bundle of the surface. -/
noncomputable abbrev canonical (s : X ⟶ Spec (.of k)) (h : IsSmoothProjectiveIntegralSurface s) :
    Stacks.Picard.ofScheme X := by
  letI : IsProjectiveVariety k s := h.1
  letI : MMP.Mori.IsVariety k s := h.1.toIsVariety
  letI : Smooth s := h.2.1
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field s)
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  exact surfaceCanonicalClass s ((MMP.Mori.isSmoothScheme_iff s).2 h.2.1) h.2.2

/-- In the chosen coordinates the coefficient of each positive exceptional divisor
is the negative of its multiplicity coordinate. -/
def HasCoordinates (s : X ⟶ Spec (.of k)) (h : IsSmoothProjectiveIntegralSurface s)
    (n : ℕ) : Prop :=
  ∃ e : (ℤ × (Fin n → ℤ)) ≃+ Stacks.Picard.ofScheme X,
    (∀ v w, form s h (e v) (e w) = v.1 * w.1 - ∑ i, v.2 i * w.2 i) ∧
      e (-3, fun _ => -1) = canonical s h

/-- An identification of the actual pulled-back sheaf identifies its Picard class. -/
theorem pullbackClass_of_iso (f : X ⟶ Y) (L : Y.Modules) (N : X.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf L)
    (hN : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf N)
    (e : (Scheme.Modules.pullback f).obj L ≅ N) :
    Stacks.Picard.schemePullbackClassHom f (Y.picardClass L hL) = X.picardClass N hN := by
  obtain ⟨l⟩ := nonempty_picardRep_picardClass_iso L hL
  obtain ⟨p⟩ := Stacks.PicardCurve.nonempty_rep_schemePullbackClass_iso f (Y.picardClass L hL)
  let c := Stacks.Picard.schemePullbackClassHom f (Y.picardClass L hL)
  exact (picardClass_picardRep c).symm.trans ((Scheme.picardClass_eq_iff X _ _ _
    hN).2 ⟨p ≪≫ (Scheme.Modules.pullback f).mapIso l ≪≫ e⟩)

/-- Addition of Cartier divisors is tensor product in the native Picard group. -/
theorem divisorClass_add (s : X ⟶ Spec (.of k)) [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] (sm : MMP.Mori.IsSmoothScheme s) (D E : Divisor X) :
    surfaceDivisorClass s sm (D + E) = surfaceDivisorClass s sm D + surfaceDivisorClass s sm E := by
  let d := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm D
  let e := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm E
  exact ((Scheme.picardClass_eq_iff X _ _ (d.add e).isInvertibleModule_divisorialSheaf
    (d.isInvertibleModule_tensorSheaf e)).2 ⟨(d.divisorialSheafTensorIso e).symm⟩).trans
      (Scheme.picardClass_tensorSheaf X _ _ d.isInvertibleModule_divisorialSheaf
        e.isInvertibleModule_divisorialSheaf (d.isInvertibleModule_tensorSheaf e)).symm

/-- Transport of the lattice and canonical bundle along an isomorphism over the field. -/
theorem coordinates_of_iso (s : X ⟶ Spec (.of k)) (r : Y ⟶ Spec (.of k))
    (hX : IsSmoothProjectiveIntegralSurface s) (hY : IsSmoothProjectiveIntegralSurface r)
    (e : X ≅ Y) (he : e.hom ≫ r = s) {n : ℕ} (h : HasCoordinates r hY n) :
    HasCoordinates s hX n := by
  letI : IsProjectiveVariety k s := hX.1
  letI : IsProjectiveVariety k r := hY.1
  letI : IsIntegral X := hX.1.toIsVariety.toIsIntegral
  letI : IsIntegral Y := hY.1.toIsVariety.toIsIntegral
  let g := Stacks.Picard.schemePullbackClassHom e.hom
  let j := Stacks.Picard.schemePullbackClassHom e.inv
  have left (x) : j (g x) = x := by
    change Stacks.Picard.schemePullbackClass e.inv (Stacks.Picard.schemePullbackClass e.hom x) = x
    rw [Stacks.Picard.schemePullbackClass_comp, e.inv_hom_id, Stacks.Picard.schemePullbackClass_id]
  have right (x) : g (j x) = x := by
    change Stacks.Picard.schemePullbackClass e.hom (Stacks.Picard.schemePullbackClass e.inv x) = x
    rw [Stacks.Picard.schemePullbackClass_comp, e.hom_inv_id, Stacks.Picard.schemePullbackClass_id]
  let φ := AddEquiv.ofBijective g ⟨Function.LeftInverse.injective left, Function.RightInverse.surjective right⟩
  obtain ⟨a, pair, can⟩ := h
  refine ⟨a.trans φ, fun v w => ?_, ?_⟩
  · exact (surfacePicardForm_pullback r s e.hom he hY.2.2 hX.2.2
      (degreeOver_eq_one_of_birational _ (MMP.Mori.isBirationalMorphism_of_isIso _))
      (a v) (a w)).trans (pair v w)
  · change g (a (-3, fun _ => -1)) = canonical s hX
    rw [can]
    exact pullbackClass_of_iso e.hom (canonicalBundle r) (canonicalBundle s) _ _
      (canonicalBundle_isoPullback s r e he)

end DelPezzo.CubicPicard
