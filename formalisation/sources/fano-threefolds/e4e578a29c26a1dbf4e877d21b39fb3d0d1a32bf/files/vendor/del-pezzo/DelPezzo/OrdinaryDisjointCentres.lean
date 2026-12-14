import DelPezzo.OrdinaryCentresProposal
import DelPezzo.QuadricPlaneCentres
import StacksFrontier.AlgebraicGeometry.Blowup.IsomorphismOffCenter.Basic
import StacksFrontier.AlgebraicGeometry.Normalization.CompletionSpecialFibrePoints

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace DelPezzo.OrdinaryCentres

variable {Y W : Scheme.{u}}

/-- The reduced ideal of the finite set in the ordinary-centres statement. -/
noncomputable abbrev finiteIdeal (S : Finset Y) (hS : IsClosed (S : Set Y)) : Y.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (⟨(S : Set Y), hS⟩ : Closeds Y)

theorem closed_finset (S : Finset Y) (hp : ∀ p ∈ S, IsClosed ({p} : Set Y)) :
    IsClosed (S : Set Y) := by
  rw [← Set.biUnion_of_singleton (S : Set Y)]
  exact isClosed_biUnion_finset hp

/-- The reduced union of a closed set with a disjoint closed point has the product ideal. -/
theorem vanishingIdeal_union_eq_mul (S T : Closeds Y) (q : Y) (hq : IsClosed ({q} : Set Y))
    (hn : q ∉ S) (hT : (T : Set Y) = (S : Set Y) ∪ {q}) :
    Scheme.IdealSheafData.vanishingIdeal T =
      Scheme.IdealSheafData.vanishingIdeal S * quadricPointIdeal q hq := by
  let I := Scheme.IdealSheafData.vanishingIdeal S
  let J := quadricPointIdeal q hq
  have hsup : I ⊔ J = ⊤ := by
    apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
    rw [Scheme.IdealSheafData.support_sup]
    apply SetLike.coe_injective
    change (I.support : Set Y) ∩ (J.support : Set Y) = ∅
    simp only [I, J, quadricPointIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_right.mpr hn)
  have he : T = S ⊔ (⟨{q}, hq⟩ : Closeds Y) := SetLike.coe_injective hT
  rw [he, Scheme.IdealSheafData.vanishingIdeal_sup]
  apply Scheme.IdealSheafData.ext
  funext U
  exact (Ideal.mul_eq_inf_of_coprime
    (show I.ideal U ⊔ J.ideal U = ⊤ from congrArg (fun K : Y.IdealSheafData => K.ideal U) hsup)).symm

/-- The finite blowup and every model isomorphic to it over the base are isomorphisms
above the entire open complement of the prescribed finite set. -/
theorem isIso_restrict_compl (g : W ⟶ Y) (S : Finset Y) (hS : IsClosed (S : Set Y))
    (e : W ≅ blowUp (finiteIdeal S hS)) (he : e.hom ≫ blowUpToBase (finiteIdeal S hS) = g) :
    IsIso (g ∣_ (⟨(S : Set Y)ᶜ, hS.isOpen_compl⟩ : Y.Opens)) := by
  let I := finiteIdeal S hS
  let U : Y.Opens := ⟨(S : Set Y)ᶜ, hS.isOpen_compl⟩
  have hs : (I.support : Set Y) = (S : Set Y) := Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have hb : IsIso (blowUpToBase I ∣_ U) := isIso_blowUpToBase_restrict_of_subset_compl_support I U
    (by rw [hs]; exact fun _ h => h)
  have heU : IsIso (e.hom ∣_ (blowUpToBase I ⁻¹ᵁ U)) := inferInstance
  subst g
  change IsIso ((e.hom ≫ blowUpToBase I) ∣_ U)
  rw [morphismRestrict_comp]
  exact IsIso.comp_isIso' heU hb

/-- Outside the finite centre, the point has a source neighbourhood on which the
supplied morphism is an open immersion. -/
theorem not_mem_exceptionalLocus_of_image_not_mem (g : W ⟶ Y) (S : Finset Y)
    (hS : IsClosed (S : Set Y)) (e : W ≅ blowUp (finiteIdeal S hS))
    (he : e.hom ≫ blowUpToBase (finiteIdeal S hS) = g) (w : W) (hn : g w ∉ S) :
    w ∉ MMP.Intersection.exceptionalLocus g := by
  let U : Y.Opens := ⟨(S : Set Y)ᶜ, hS.isOpen_compl⟩
  letI : IsIso (g ∣_ U) := isIso_restrict_compl g S hS e he
  intro h
  apply (MMP.Intersection.mem_exceptionalLocus_iff.mp h) (g ⁻¹ᵁ U) hn
  rw [← morphismRestrict_ι]
  infer_instance

/-- An isomorphism is the blowup of the empty reduced finite set over its target. -/
theorem of_isIso (g : W ⟶ Y) [IsIso g] : IsBlowupOfFiniteClosedPoints g := by
  let S : Finset Y := ∅
  have hs : IsClosed (S : Set Y) := by
    rw [show (S : Set Y) = ∅ from Finset.coe_empty]
    exact isClosed_empty
  let I := finiteIdeal S hs
  letI : IsIso (blowUpToBase I) := isIso_blowUpToBase_of_support_eq_empty I
    ((Scheme.IdealSheafData.coe_support_vanishingIdeal _).trans Finset.coe_empty)
  refine ⟨S, hs, fun p hp => (Finset.notMem_empty p hp).elim,
    asIso g ≪≫ (asIso (blowUpToBase I)).symm, ?_⟩
  change (g ≫ inv (blowUpToBase I)) ≫ blowUpToBase I = g
  simp

private theorem isIso_of_cartesian_iso {A B C D : Scheme.{u}} {a : A ⟶ B} {b : A ⟶ C}
    {f : B ⟶ D} {j : C ⟶ D} (h : IsPullback a b f j) (hb : IsIso b) (hj : IsIso j) :
    IsIso f := by
  letI : IsIso a := h.isIso_fst_of_isIso hj
  letI : IsIso (a ≫ f) := h.w ▸ IsIso.comp_isIso' hb hj
  exact IsIso.of_isIso_comp_left a f

/-- On an open over which a morphism is an isomorphism, the actual scheme fibre at
every point is its residue-field spectrum. -/
theorem isIso_fibre_of_restrict (g : W ⟶ Y) (U : Y.Opens) (x : Y) (hx : x ∈ U)
    (hi : IsIso (g ∣_ U)) : IsIso (g.fiberToSpecResidueField x) := by
  let y : U.toScheme := ⟨x, hx⟩
  letI : IsIso (g ∣_ U) := hi
  have hb : IsIso ((g ∣_ U).fiberToSpecResidueField y) := inferInstanceAs (IsIso (pullback.snd _ _))
  letI : IsIso (U.ι.residueFieldMap y) :=
    Scheme.instIsIsoCommRingCatResidueFieldMapOfIsOpenImmersion U.ι y
  exact isIso_of_cartesian_iso
    (isPullback_fiberToSpecResidueField_of_isPullback (isPullback_morphismRestrict g U).flip y)
    hb (inferInstanceAs (IsIso (Spec.map (U.ι.residueFieldMap y))))

/-- Every closed point on that open has a unique preimage and this point is closed. -/
theorem exists_closed_lift (g : W ⟶ Y) (U : Y.Opens) (x : Y) (hx : x ∈ U)
    (hc : IsClosed ({x} : Set Y)) (hi : IsIso (g ∣_ U)) :
    ∃ (w : W), IsClosed ({w} : Set W) ∧ g w = x ∧ g ⁻¹' {x} = {w} := by
  obtain ⟨w, hw⟩ := exists_preimage_eq_singleton_of_isIso_fiberToSpecResidueField g x
    (isIso_fibre_of_restrict g U x hx hi)
  have hclosed : IsClosed ({w} : Set W) := hw ▸ hc.preimage g.continuous
  exact ⟨w, hclosed, (Set.ext_iff.mp hw w).mpr rfl, hw⟩

/-- The scheme-theoretic inverse image of a reduced closed point on the isomorphism
open is its actual reduced preimage. -/
theorem comap_pointIdeal_of_restrict (g : W ⟶ Y) (U : Y.Opens) (w : W) (hw : IsClosed ({w} : Set W))
    (hc : IsClosed ({g w} : Set Y)) (hx : g w ∈ U) (hi : IsIso (g ∣_ U)) :
    (quadricPointIdeal (g w) hc).comap g = quadricPointIdeal w hw := by
  obtain ⟨w', -, -, he⟩ := exists_closed_lift g U (g w) hx hc hi
  have hh : w = w' := (Set.ext_iff.mp he w).mp rfl
  subst w'
  exact comap_vanishingIdeal_singleton_of_isIso_fiberToSpecResidueField g
    (isIso_fibre_of_restrict g U (g w) hx hi) he hc hw

end DelPezzo.OrdinaryCentres
