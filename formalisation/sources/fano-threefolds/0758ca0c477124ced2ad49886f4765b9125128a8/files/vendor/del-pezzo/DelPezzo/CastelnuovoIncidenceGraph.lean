import DelPezzo.CastelnuovoIncidence
import StacksFrontier.AlgebraicGeometry.Constructions.GeneratingSectionsRestrict
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeFactorization
import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.Ratio

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.NonvanishingOpen (nonvanishingOpen)
open AlgebraicGeometry.SectionsEqualizer (pullbackGlobalSections_comp pullbackGlobalSections_smul)

universe u

namespace DelPezzo

noncomputable section

private local instance invertibleForPencilZeroScheme {X : Scheme.{u}} (L : X.Modules)
    [h : Stacks.Ample.IsInvertibleModule X L] :
    SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := h

/-- The incidence condition on an arbitrary test scheme, with the same parameter function
that the morphism pulls back from the affine line. -/
theorem affinePencil_factors_iff {X Y : Scheme.{u}} (L : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (s t : Γ(L, ⊤))
    (j : Y ⟶ AffineSpace (ULift.{u} Unit) X) :
    let Z := affinePencilIncidence L s t
    let p := AffineSpace (ULift.{u} Unit) X ↘ X
    (∃ l : Y ⟶ Z.subscheme, l ≫ Z.subschemeι = j) ↔
      pullbackGlobalSections (j ≫ p) L s +
        j.appTop (AffineSpace.coord X (ULift.up ())) • pullbackGlobalSections (j ≫ p) L t = 0 := by
  let p := AffineSpace (ULift.{u} Unit) X ↘ X
  let M := (Scheme.Modules.pullback p).obj L
  let z := AffineSpace.coord X (ULift.up () : ULift.{u} Unit)
  let w : Γ(M, ⊤) := ∑ i : Fin 2, (![1,z] i : Γ(AffineSpace (ULift.{u} Unit) X, ⊤)) •
    pullbackGlobalSections p L (![s,t] i)
  change (∃ l : Y ⟶ (zeroScheme _ M w).subscheme, l ≫ (zeroScheme _ M w).subschemeι = j) ↔ _
  rw [← pullbackSection_eq_zero_iff_factorsThrough_zeroScheme]
  let e := (Scheme.Modules.pullbackComp j p).app L
  have he : e.hom.app ⊤ (pullbackGlobalSections j M w) =
      pullbackGlobalSections (j ≫ p) L s + j.appTop z • pullbackGlobalSections (j ≫ p) L t := by
    simp [w, M, e, Fin.sum_univ_two, pullbackGlobalSections_smul, Scheme.Modules.Hom.app_smul]
    exact congrArg₂ (· + ·) (pullbackGlobalSections_comp j p L s)
      (congrArg (j.appTop z • ·) (pullbackGlobalSections_comp j p L t))
  rw [← he]
  constructor
  · intro hz
    rw [hz, map_zero]
  · intro hz
    apply (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).1
    rwa [map_zero]

/-- Where t generates the line bundle, the unique point of the incidence above a test morphism
has affine coordinate −s/t. This uniqueness includes nonreduced test schemes. -/
theorem existsUnique_affinePencil_lift {X Y : Scheme.{u}} (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] (s t : Γ(L, ⊤)) (g : Y ⟶ X)
    (hg : g ⁻¹ᵁ nonvanishingOpen X L t = ⊤) :
    let Z := affinePencilIncidence L s t
    ∃! l : Y ⟶ Z.subscheme, l ≫ Z.subschemeι ≫ (AffineSpace (ULift.{u} Unit) X ↘ X) = g := by
  let M := (Scheme.Modules.pullback g).obj L
  let v := pullbackGlobalSections g L t
  let u := pullbackGlobalSections g L s
  have hv : (⊤ : Y.Opens) ≤ nonvanishingOpen Y M v := by
    rw [Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections,
      hg]
  let a := Stacks.ProjectiveFromSections.div v hv (-u)
  have hres : Stacks.ProjectiveFromSections.resT ⊤ v = v := by
    change M.presheaf.map (𝟙 _) v = v
    exact CategoryTheory.Functor.map_id_apply _ _ _
  have ha : a • v = -u := by
    have eqn := Stacks.ProjectiveFromSections.div_smul v hv (-u)
    rw [hres] at eqn
    exact eqn
  let j := AffineSpace.homOfVector g (fun _ : ULift.{u} Unit => a)
  let Z := affinePencilIncidence L s t
  have hj := (affinePencil_factors_iff L s t j).2 (by
    dsimp only
    have hbase : j ≫ (AffineSpace (ULift.{u} Unit) X ↘ X) = g := AffineSpace.homOfVector_over _ _
    have hcoord : j.appTop (AffineSpace.coord X (ULift.up () : ULift.{u} Unit)) = a :=
      AffineSpace.homOfVector_appTop_coord _ _ _
    rw [hbase, hcoord]
    exact (congrArg (u + ·) ha).trans (add_neg_cancel u))
  obtain ⟨l, hl⟩ := hj
  refine ⟨l, ?_, ?_⟩
  · change l ≫ Z.subschemeι ≫ _ = g
    rw [← Category.assoc, hl]
    exact AffineSpace.homOfVector_over _ _
  intro m hm
  apply (cancel_mono Z.subschemeι).1
  rw [hl]
  have hm' : (m ≫ Z.subschemeι) ≫ (AffineSpace (ULift.{u} Unit) X ↘ X) = g := by
    simpa [Category.assoc] using hm
  have h := (affinePencil_factors_iff L s t (m ≫ Z.subschemeι)).1 ⟨m, rfl⟩
  dsimp only at h
  rw [hm'] at h
  let b := (m ≫ Z.subschemeι).appTop (AffineSpace.coord X (ULift.up () : ULift.{u} Unit))
  change u + b • v = 0 at h
  have hb : b • v = -u := eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans h)
  apply AffineSpace.hom_ext
  · exact hm'.trans (AffineSpace.homOfVector_over g (fun _ : ULift.{u} Unit => a)).symm
  · intro i
    rw [Subsingleton.elim i (ULift.up ())]
    change b = j.appTop (AffineSpace.coord X (ULift.up ()))
    rw [show j.appTop (AffineSpace.coord X (ULift.up () : ULift.{u} Unit)) = a from
      AffineSpace.homOfVector_appTop_coord _ _ _]
    apply Stacks.ProjectiveFromSections.smul_injective v hv
    change b • Stacks.ProjectiveFromSections.resT ⊤ v = a • Stacks.ProjectiveFromSections.resT ⊤ v
    rw [hres, hb, ha]

/-- The projection of the closed incidence is an isomorphism over the open on which t is a
generator. This exhibits the graph even when the rest of the pencil has base points. -/
theorem isIso_affinePencil_projection_restrict {X : Scheme.{u}} (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] (s t : Γ(L, ⊤)) :
    let Z := affinePencilIncidence L s t
    let π := Z.subschemeι ≫ (AffineSpace (ULift.{u} Unit) X ↘ X)
    IsIso (π ∣_ nonvanishingOpen X L t) := by
  let Z := affinePencilIncidence L s t
  let π := Z.subschemeι ≫ (AffineSpace (ULift.{u} Unit) X ↘ X)
  let U := nonvanishingOpen X L t
  let V := π ⁻¹ᵁ U
  let q := π ∣_ U
  have htop : U.ι ⁻¹ᵁ U = ⊤ := by simp
  obtain ⟨l, hl, uniq⟩ := existsUnique_affinePencil_lift L s t U.ι htop
  change l ≫ π = U.ι at hl
  let pb := (isPullback_morphismRestrict π U).flip
  let inv := pb.lift l (𝟙 _) (by simpa using hl)
  have hinv : inv ≫ V.ι = l := pb.lift_fst _ _ _
  have hq : inv ≫ q = 𝟙 _ := pb.lift_snd _ _ _
  refine ⟨⟨inv, ?_, hq⟩⟩
  apply (cancel_mono V.ι).1
  rw [Category.assoc, hinv, Category.id_comp]
  have hcomp : q ≫ U.ι = V.ι ≫ π := (morphismRestrict_ι π U)
  obtain ⟨w, _, hw⟩ := existsUnique_affinePencil_lift L s t (q ≫ U.ι) (by
    change q ⁻¹ᵁ (U.ι ⁻¹ᵁ U) = ⊤
    exact (congrArg (fun V : U.toScheme.Opens => q ⁻¹ᵁ V) htop).trans (by simp))
  exact (hw (q ≫ l) (by change (q ≫ l) ≫ π = q ≫ U.ι; rw [Category.assoc, hl])).trans (hw V.ι hcomp.symm).symm

end

end DelPezzo
