import MMP.AlgebraicGeometry.MMP.Abundance.Basic
import MMP.AlgebraicGeometry.Morphisms.HProjective
import MMP.AlgebraicGeometry.Resolution.Blowup.SncValuationExtraction
import MMP.AlgebraicGeometry.Resolution.Blowup.VarietyProjective
import MMP.AlgebraicGeometry.Resolution.SmoothCentreBlowup
import MMP.AlgebraicGeometry.Singularities.Discrepancy.Valuation
import StacksFrontier.AlgebraicGeometry.Blowup.RegularSurfaceBlowupGlobal
import StacksFrontier.AlgebraicGeometry.SchemeTheoreticImage.Variety

/-! Resolve a dominant rational map on its original source. Take
the scheme-theoretic image of the graph, then dominate its first
projection by a sequence of blowups along smooth centres. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u
namespace FanoThreefolds.PanelE.GenusBound.Ratio
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {Y Z G : Scheme.{u}}

private theorem graph_section [IsIntegral G] [IsIntegral Y]
    (r : G ⟶ Y) [IsSeparated r] (U : Y.Opens) [Nonempty U]
    (j : U.toScheme ⟶ G) [IsDominant j] (sectionEq : j ≫ r = U.ι) :
    MMP.Mori.IsBirationalMorphism r ∧ ∀ {W : Scheme.{u}} (a : W ⟶ G),
      Surjective (a ≫ r) → IsDominant a := by
  let V := r ⁻¹ᵁ U
  have mem (x : U) : j x ∈ V := by
    change r (j x) ∈ U
    rw [← Scheme.Hom.comp_apply,sectionEq]
    exact x.property
  have inside : Set.range j ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    exact mem x
  let h := IsOpenImmersion.lift V.ι j inside
  have fac : h ≫ V.ι = j := IsOpenImmersion.lift_fac _ _ _
  letI : IsDominant (h ≫ V.ι) := by rw [fac]; infer_instance
  letI : IsDominant h := IsDominant.of_comp_of_isOpenImmersion h V.ι
  let b := r.resLE U V le_rfl
  have base : b ≫ U.ι = V.ι ≫ r := Scheme.Hom.resLE_comp_ι r (U:=U) (V:=V) le_rfl
  have sec : h ≫ b = 𝟙 _ := by
    rw [← cancel_mono U.ι,Category.assoc,base,← Category.assoc,fac,sectionEq,Category.id_comp]
  have agree : b ≫ j = V.ι := by
    refine ext_of_isDominant_of_isSeparated r ?_ h ?_
    · rw [Category.assoc,sectionEq,base]
    · rw [← Category.assoc,sec,Category.id_comp,fac]
  have inv : b ≫ h = 𝟙 _ := by
    rw [← cancel_mono V.ι,Category.assoc,fac,agree,Category.id_comp]
  letI : IsIso b := ⟨h,inv,sec⟩
  obtain ⟨x⟩ : Nonempty U := inferInstance
  refine ⟨MMP.Flips.isBirationalMorphism_of_isIso_resLE r V U ⟨j x,mem x⟩
    ⟨x.val,x.property⟩ le_rfl (inferInstanceAs (IsIso b)),?_⟩
  intro W a sur
  letI := sur
  refine ⟨Dense.mono ?_ j.denseRange⟩
  rintro _ ⟨u,rfl⟩
  obtain ⟨w,hw⟩ := (a ≫ r).surjective (U.ι u)
  let v : V := ⟨a w,show (a ≫ r) w ∈ U by rw [hw]; exact u.property⟩
  have val : b v = u := by
    apply U.ι.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply,base,Scheme.Hom.comp_apply]
    exact hw
  refine ⟨w,?_⟩
  change V.ι v = j u
  rw [← agree,Scheme.Hom.comp_apply,val]

set_option maxHeartbeats 450000 in
private theorem graph_datum (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s]
    (q : Z ⟶ Spec (.of k)) [vz : IsProjectiveVariety k q]
    (U : Y.Opens) [Nonempty U] (g : U.toScheme ⟶ Z) [IsDominant g] (tri : g ≫ q = U.ι ≫ s) :
    ∃ (T : Scheme.{u}) (r : T ⟶ Y) (l : T ⟶ Z), IsIntegral T ∧ IsProjectiveMorphism r ∧
      MMP.Mori.IsBirationalMorphism r ∧ IsDominant l ∧ l ≫ q = r ≫ s ∧
      ∀ {W : Scheme.{u}} (a : W ⟶ T), Surjective (a ≫ r) → IsDominant a := by
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : IsProper q := isProper_of_isProjectiveMorphism q vz.isProjective
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian Y := ⟨⟩
  letI : NoetherianSpace Y := AlgebraicGeometry.IsNoetherian.noetherianSpace (X := Y)
  letI : NoetherianSpace U := NoetherianSpace.set (U : Set Y)
  let f : U.toScheme ⟶ Limits.pullback q s := Limits.pullback.lift g U.ι tri
  letI : QuasiCompact f := quasiCompact_of_noetherianSpace_source f
  let r := f.imageι ≫ Limits.pullback.snd q s
  let l := f.imageι ≫ Limits.pullback.fst q s
  have proj : IsProjectiveMorphism r :=
    (MMP.isProjectiveMorphism_of_isClosedImmersion f.imageι).comp (vz.isProjective.baseChange s)
  letI : IsProper r := isProper_of_isProjectiveMorphism r proj
  letI : IsIntegral f.image := (Scheme.Hom.isVariety_image k f (Limits.pullback.snd q s ≫ s)).toIsIntegral
  have sectionEq : f.toImage ≫ r = U.ι := by
    unfold r
    rw [← Category.assoc,Scheme.Hom.toImage_imageι]
    exact Limits.pullback.lift_snd _ _ _
  have maps : f.toImage ≫ l = g := by
    unfold l
    rw [← Category.assoc,Scheme.Hom.toImage_imageι]
    exact Limits.pullback.lift_fst _ _ _
  letI : IsDominant (f.toImage ≫ l) := by rw [maps]; infer_instance
  obtain ⟨bir,dom⟩ := graph_section r U f.toImage sectionEq
  refine ⟨_,r,l,inferInstance,proj,bir,IsDominant.of_comp f.toImage l,?_,dom⟩
  unfold l r
  rw [Category.assoc,Category.assoc,Limits.pullback.condition]

private abbrev smoothStep (k : Type u) [Field k] : MorphismProperty Scheme.{u} :=
  fun X T f => ∃ (t : T ⟶ Spec (.of k)) (I : T.IdealSheafData),
    MMP.Mori.IsVariety k t ∧ MMP.Resolution.IsSmoothBlowup t I ∧ I.support ≠ ⊤ ∧
      ∃ e : X ≅ blowUp I, e.hom ≫ blowUpToBase I = f

private theorem smooth_sequence (B : MMP.Resolution.ClosedBlowupSequence Y) :
    ∀ (s : Y ⟶ Spec (.of k)), IsVariety k s → B.IsSmooth s → Nonempty B.target →
      (smoothStep k).multiplicativeClosure B.toBase ∧ IsVariety k (B.toBase ≫ s) ∧
        IsProper B.toBase := by
  induction B with
  | nil X =>
    intro s v _ _
    refine ⟨MorphismProperty.multiplicativeClosure.id X,?_,?_⟩
    · change IsVariety k (𝟙 X ≫ s)
      rwa [Category.id_comp]
    · exact inferInstanceAs (IsProper (𝟙 X))
  | cons I B ih =>
    intro s v sm ne
    obtain ⟨ambient,centre,tail⟩ := sm
    have nz : I ≠ ⊥ := by
      rintro rfl
      exact (isEmpty_blowUp_bot _).false (B.toBase ne.some)
    letI := v
    obtain ⟨variety,proj,_⟩ :=
      MMP.Flips.ResolutionInputs.isVariety_blowUp_and_isProjective_and_isBirational s I nz
    obtain ⟨steps,target,proper⟩ := ih (blowUpToBase I ≫ s) variety tail ne
    letI := v.toIsIntegral
    have properCentre : I.support ≠ ⊤ := mt Scheme.IdealSheafData.support_eq_top_iff.mp nz
    refine ⟨.comp_of _ _ steps ⟨s,I,v,⟨ambient,centre⟩,properCentre,Iso.refl _,Category.id_comp _⟩,?_,?_⟩
    · change IsVariety k ((B.toBase ≫ blowUpToBase I) ≫ s)
      rwa [Category.assoc]
    · letI := proj.isProper
      letI := proper
      exact inferInstanceAs (IsProper (B.toBase ≫ blowUpToBase I))

set_option maxHeartbeats 500000 in
/-- A proper source over the original field where the dominant
rational map to Z is everywhere defined. The direct image of the
structure sheaf along its map to Y has no higher cohomology sheaves. -/
theorem resolve_dominant [CharZero k]
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (q : Z ⟶ Spec (.of k)) [vz : IsProjectiveVariety k q]
    (U : Y.Opens) (g : U.toScheme ⟶ Z) [IsDominant g] (tri : g ≫ q = U.ι ≫ s) :
    ∃ (W : Scheme.{u}) (b : W ⟶ Y) (f : W ⟶ Z),
      IsVariety k (b ≫ s) ∧ IsProper b ∧ IsProper f ∧ IsDominant f ∧
      f ≫ q = b ≫ s ∧ IsIso b.c ∧
      ∀ i : ℕ, 0 < i → Limits.IsZero (((Scheme.Modules.pushforward b).rightDerived i).obj
        (SheafOfModules.unit W.ringCatSheaf)) := by
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsIntegral Z := vz.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : IsProper q := isProper_of_isProjectiveMorphism q vz.isProjective
  letI : Nonempty U := g.denseRange.nonempty
  obtain ⟨T,r,l,intT,proj,bir,dom,eq,transfer⟩ := graph_datum s q U g tri
  letI := intT
  letI := dom
  obtain ⟨_,_,B,a,sm,bb,fa⟩ := MMP.Resolution.exists_iso_blowUp_of_isSmoothScheme s
    (IsProjectiveVariety.isQuasiProjectiveVariety k s) ((MMP.Mori.isSmoothScheme_iff s).2
      (inferInstanceAs (Smooth s))) r proj bir
  have ne : Nonempty B.target := by
    obtain ⟨e,_⟩ := bb
    obtain ⟨y,hy⟩ := e.dense_target.nonempty
    exact ⟨(e.iso.inv ⟨y,hy⟩).val⟩
  obtain ⟨chain,variety,proper⟩ := smooth_sequence B s vy.toIsVariety sm ne
  letI := proper
  letI : IsDominant B.toBase := bb.isDominant
  letI : IsDominant a := transfer a (by rw [fa]; infer_instance)
  have square : (a ≫ l) ≫ q = B.toBase ≫ s := by
    rw [Category.assoc,eq,← Category.assoc,fa]
  letI : IsProper ((a ≫ l) ≫ q) := by rw [square]; infer_instance
  obtain ⟨unit,acyclic⟩ :=
    MMP.LcBpf.isIso_c_and_isZero_rightDerived_of_multiplicativeClosure_smoothBlowup k B.toBase chain
  exact ⟨B.target,B.toBase,a ≫ l,variety,proper,IsProper.of_comp _ q,inferInstance,square,unit,acyclic⟩

end
end FanoThreefolds.PanelE.GenusBound.Ratio
