import DelPezzo.QuadricPointNormalization
import MMP.AlgebraicGeometry.Singularities.Discrepancy.Valuation

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u

namespace DelPezzo

noncomputable section

/-- An isomorphism carrying one closed point to another lifts to the actual blowups, with the
specified isomorphism on the base. -/
theorem exists_quadricPointBlowup_iso_of_iso {X Y : Scheme.{u}} (e : X ≅ Y)
    (p : X) (q : Y) (hp : IsClosed ({p} : Set X)) (hq : IsClosed ({q} : Set Y))
    (he : e.hom p = q) :
    ∃ a : blowUp (quadricPointIdeal p hp) ≅ blowUp (quadricPointIdeal q hq),
      a.hom ≫ blowUpToBase (quadricPointIdeal q hq) =
        blowUpToBase (quadricPointIdeal p hp) ≫ e.hom := by
  subst q
  have hI : (quadricPointIdeal (e.hom p) hq).comap e.hom = quadricPointIdeal p hp :=
    pointIdeal_comap_isOpenImmersion e.hom p hp hq
  have hpb := exists_isPullback_blowUpToBase_comap e.hom (quadricPointIdeal (e.hom p) hq)
  rw [hI] at hpb
  obtain ⟨a, ha⟩ := hpb
  letI : IsIso a := ha.isIso_snd_of_isIso
  exact ⟨asIso a, ha.w.symm⟩

/-- A commuting square intertwining the projection to a ruling identifies the two marked
strict-transform carriers, including their closures over the blowup centre. -/
theorem quadricRulingTransform_preimage_of_iso {Z Z' Q Q' L L' : Scheme.{u}}
    (π : Z ⟶ Q) (π' : Z' ⟶ Q') (f : Q ⟶ L) (f' : Q' ⟶ L')
    (a : Z ≅ Z') (e : Q ≅ Q') (g : L ≅ L')
    (hπ : a.hom ≫ π' = π ≫ e.hom) (hf : e.hom ≫ f' = f ≫ g.hom) (p : Q) :
    a.hom ⁻¹' quadricRulingTransform π' f' (e.hom p) = quadricRulingTransform π f p := by
  have h₁ (z : Z) : π' (a.hom z) = e.hom (π z) :=
    congrArg (fun v : Z ⟶ Q' ↦ v z) hπ
  have h₂ (x : Q) : f' (e.hom x) = g.hom (f x) :=
    congrArg (fun v : Q ⟶ L' ↦ v x) hf
  unfold quadricRulingTransform
  rw [a.hom.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage a.hom.continuous]
  congr 1
  ext z
  change (f' (π' (a.hom z)) = f' (e.hom p) ∧ π' (a.hom z) ≠ e.hom p) ↔
    f (π z) = f p ∧ π z ≠ p
  simp only [h₁, h₂]
  exact and_congr g.hom.isOpenEmbedding.injective.eq_iff
    (not_congr e.hom.isOpenEmbedding.injective.eq_iff)

/-- The identification of the closed carriers gives equality of the ideals defining the reduced
strict transforms. -/
theorem quadricRulingTransform_vanishingIdeal_comap_of_iso {Z Z' Q Q' L L' : Scheme.{u}}
    (π : Z ⟶ Q) (π' : Z' ⟶ Q') (f : Q ⟶ L) (f' : Q' ⟶ L')
    (a : Z ≅ Z') (e : Q ≅ Q') (g : L ≅ L')
    (hπ : a.hom ≫ π' = π ≫ e.hom) (hf : e.hom ≫ f' = f ≫ g.hom) (p : Q) :
    (Scheme.IdealSheafData.vanishingIdeal
      (⟨quadricRulingTransform π' f' (e.hom p), isClosed_closure⟩ : Closeds Z')).comap a.hom =
    Scheme.IdealSheafData.vanishingIdeal
      (⟨quadricRulingTransform π f p, isClosed_closure⟩ : Closeds Z) := by
  let C : Closeds Z' := ⟨quadricRulingTransform π' f' (e.hom p), isClosed_closure⟩
  let I := Scheme.IdealSheafData.vanishingIdeal C
  have hC : I.support = C :=
    SetLike.coe_injective (Scheme.IdealSheafData.coe_support_vanishingIdeal C)
  have hI : I.radical = I := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support, hC]
  have hR : (I.comap a.hom).radical = I.comap a.hom := by rw [radical_comap_open, hI]
  change I.comap a.hom = _
  rw [← hR, ← Scheme.IdealSheafData.vanishingIdeal_support]
  congr 1
  rw [Scheme.IdealSheafData.support_comap, hC]
  exact SetLike.coe_injective
    (quadricRulingTransform_preimage_of_iso π π' f f' a e g hπ hf p)

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- Transport an actual rational-map birational morphism along an isomorphism of its source. -/
theorem isBirationalMorphism_iso_hom_comp {X Y Z : Scheme.{u}} (e : X ≅ Y)
    (f : Y ⟶ Z) (hf : MMP.Mori.IsBirationalMorphism f) :
    MMP.Mori.IsBirationalMorphism (e.hom ≫ f) := by
  letI : IsDominant f := hf.isDominant
  obtain ⟨r, hr⟩ := hf
  rw [Scheme.PartialIso.toRationalMap, Scheme.Hom.toRationalMap,
    Scheme.PartialMap.toRationalMap_eq_iff] at hr
  obtain ⟨W, hW, hrW, _, h⟩ := hr
  have hrW' : W ≤ r.source := hrW
  have hw : W.ι ≫ f = Y.homOfLE hrW' ≫ r.iso.hom ≫ r.target.ι := by simpa using h.symm
  letI : IsOpenImmersion (W.ι ≫ f) := by rw [hw]; infer_instance
  letI : IsDominant W.ι := Opens.isDominant_ι hW
  let s := W.ι ≫ e.inv
  let b := e.hom ≫ f
  have hsb : s ≫ b = W.ι ≫ f := by simp [s, b]
  letI : IsOpenImmersion (s ≫ b) := by rw [hsb]; infer_instance
  change MMP.Mori.IsBirationalMorphism b
  refine ⟨⟨s.opensRange, s.denseRange, (s ≫ b).opensRange, (s ≫ b).denseRange,
    s.isoOpensRange.symm ≪≫ (s ≫ b).isoOpensRange⟩, ?_⟩
  rw [Scheme.PartialIso.toRationalMap, Scheme.Hom.toRationalMap,
    Scheme.PartialMap.toRationalMap_eq_iff]
  refine ⟨s.opensRange, s.denseRange, le_rfl, (le_top : s.opensRange ≤ ⊤), ?_⟩
  simp

/-- It suffices to construct the plane morphism with its two labelled fibres at any one
specified closed quadric point. -/
theorem quadricToPlaneAt_of_closedPoint (k : Type u) [Field k] [IsAlgClosed k]
    (p q : (pullback (projToSpecCoeff k 1) (projToSpecCoeff k 1) : Scheme.{u}))
    (hp : IsClosed ({p} : Set _)) (hq : IsClosed ({q} : Set _)) :
    QuadricToPlaneAt k q hq → QuadricToPlaneAt k p hp := by
  let l := projToSpecCoeff k 1
  let f := pullback.fst l l
  let g := pullback.snd l l
  let π := blowUpToBase (quadricPointIdeal p hp)
  let π' := blowUpToBase (quadricPointIdeal q hq)
  obtain ⟨e, e₁, e₂, hpq, he₁, _, h₁, h₂⟩ :=
    exists_quadric_factorwise_iso_of_closedPoints k p q hp hq
  obtain ⟨α, hα⟩ := exists_quadricPointBlowup_iso_of_iso e p q hp hq hpq
  have hα' : α.hom ≫ π' = π ≫ e.hom := hα
  have h₁' : e.hom ≫ f = f ≫ e₁.hom := h₁
  have h₂' : e.hom ≫ g = g ≫ e₂.hom := h₂
  rintro ⟨φ, hφ, hbir, a, b, ha, hb, hab, hfa, hfb, β, hβ⟩
  refine ⟨α.hom ≫ φ, ?_, isBirationalMorphism_iso_hom_comp α φ hbir,
    a, b, ha, hb, hab, ?_, ?_, α ≪≫ β, ?_⟩
  · change (α.hom ≫ φ) ≫ projToSpecCoeff k 2 = π ≫ f ≫ l
    have hφ' : φ ≫ projToSpecCoeff k 2 = π' ≫ f ≫ l := hφ
    rw [Category.assoc, hφ', ← Category.assoc, hα', Category.assoc,
      ← Category.assoc e.hom f l, h₁', Category.assoc, he₁]
  · change α.hom ⁻¹' (φ ⁻¹' {a}) = quadricRulingTransform π f p
    rw [hfa]
    have h := quadricRulingTransform_preimage_of_iso π π' f f α e e₁ hα' h₁' p
    rwa [hpq] at h
  · change α.hom ⁻¹' (φ ⁻¹' {b}) = quadricRulingTransform π g p
    rw [hfb]
    have h := quadricRulingTransform_preimage_of_iso π π' g g α e e₂ hα' h₂' p
    rwa [hpq] at h
  · change (α.hom ≫ β.hom) ≫ _ = α.hom ≫ φ
    rw [Category.assoc, hβ]

end

end DelPezzo
