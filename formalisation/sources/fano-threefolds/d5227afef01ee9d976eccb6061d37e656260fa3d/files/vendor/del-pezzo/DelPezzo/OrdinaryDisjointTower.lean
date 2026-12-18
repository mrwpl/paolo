import DelPezzo.OrdinaryDisjointCentres
import StacksFrontier.AlgebraicGeometry.Blowup.TwoStepTower

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace DelPezzo.OrdinaryCentres

variable {Y W : Scheme.{u}}

/-- Transport a second point blowup from the specified model, then apply the product-ideal
tower isomorphism over the original base. -/
private theorem step_over_product (g : W ⟶ Y) (I J L : Y.IdealSheafData)
    (e : W ≅ blowUp I) (he : e.hom ≫ blowUpToBase I = g) (w : W)
    (hw : IsClosed ({w} : Set W)) (hJ : J.comap g = quadricPointIdeal w hw) (hL : L = I * J) :
    ∃ a : blowUp (quadricPointIdeal w hw) ≅ blowUp L,
      a.hom ≫ blowUpToBase L = blowUpToBase (quadricPointIdeal w hw) ≫ g := by
  let K := J.comap (blowUpToBase I)
  have hK : K.comap e.hom = quadricPointIdeal w hw := by
    change (J.comap (blowUpToBase I)).comap e.hom = _
    rw [← Scheme.IdealSheafData.comap_comp, he, hJ]
  have hpb := exists_isPullback_blowUpToBase_comap e.hom K
  rw [hK] at hpb
  obtain ⟨a, ha⟩ := hpb
  letI : IsIso a := ha.isIso_snd_of_isIso
  let E : Over.mk (blowUpToBase K ≫ blowUpToBase I) ≅ Over.mk (blowUpToBase L) := by
    rw [hL]
    exact blowUpMulIso I J
  let F := (Over.forget Y).mapIso E
  have hF : F.hom ≫ blowUpToBase L = blowUpToBase K ≫ blowUpToBase I := Over.w E.hom
  refine ⟨asIso a ≪≫ F, ?_⟩
  change (a ≫ F.hom) ≫ blowUpToBase L = _
  rw [Category.assoc, hF, ← Category.assoc, ← ha.w, Category.assoc, he]

/-- Blowing up a closed point above the complement of a finite reduced centre gives the
actual blowup at the enlarged reduced centre, compatibly with the specified maps. -/
theorem add_point_iso [DecidableEq Y] (g : W ⟶ Y) (S : Finset Y) (hS : IsClosed (S : Set Y))
    (e : W ≅ blowUp (finiteIdeal S hS)) (he : e.hom ≫ blowUpToBase (finiteIdeal S hS) = g)
    (w : W) (hw : IsClosed ({w} : Set W)) (hc : IsClosed ({g w} : Set Y)) (hn : g w ∉ S) :
    ∃ hT : IsClosed ((insert (g w) S : Finset Y) : Set Y),
      ∃ a : blowUp (quadricPointIdeal w hw) ≅ blowUp (finiteIdeal (insert (g w) S) hT),
        a.hom ≫ blowUpToBase (finiteIdeal (insert (g w) S) hT) = blowUpToBase (quadricPointIdeal w hw) ≫ g := by
  have hT : IsClosed ((insert (g w) S : Finset Y) : Set Y) := by
    rw [Finset.coe_insert, ← Set.singleton_union]
    exact hc.union hS
  let U : Y.Opens := ⟨(S : Set Y)ᶜ, hS.isOpen_compl⟩
  refine ⟨hT, step_over_product g (finiteIdeal S hS) (quadricPointIdeal (g w) hc) _ e he w hw
    (comap_pointIdeal_of_restrict g U w hw hc hn (isIso_restrict_compl g S hS e he)) ?_⟩
  apply vanishingIdeal_union_eq_mul (⟨(S : Set Y), hS⟩ : Closeds Y)
    ⟨((insert (g w) S : Finset Y) : Set Y), hT⟩ (g w) hc hn
  change ((insert (g w) S : Finset Y) : Set Y) = (S : Set Y) ∪ {g w}
  rw [Finset.coe_insert, Set.union_singleton]

/-- Closure of the finite-ordinary-centre predicate under a point blowup off the
previous finite set. -/
theorem add_point (g : W ⟶ Y) (S : Finset Y) (hS : IsClosed (S : Set Y))
    (hpoints : ∀ p ∈ S, IsClosed ({p} : Set Y)) (e : W ≅ blowUp (finiteIdeal S hS))
    (he : e.hom ≫ blowUpToBase (finiteIdeal S hS) = g) (w : W)
    (hw : IsClosed ({w} : Set W)) (hc : IsClosed ({g w} : Set Y)) (hn : g w ∉ S) :
    IsBlowupOfFiniteClosedPoints (blowUpToBase (quadricPointIdeal w hw) ≫ g) := by
  classical
  obtain ⟨hT, a, ha⟩ := add_point_iso g S hS e he w hw hc hn
  refine ⟨insert (g w) S, hT, ?_, a, ha⟩
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | h
  · exact hc
  · exact hpoints p h

/-- Any specified member of a finite reduced centre can be taken last. Before that final
blowup its scheme fibre is a single reduced closed point above the chosen member. -/
theorem remove_point [DecidableEq Y] (S : Finset Y) (hS : IsClosed (S : Set Y))
    (hpoints : ∀ q ∈ S, IsClosed ({q} : Set Y)) (p : Y) (hp : p ∈ S) :
    ∃ hT : IsClosed ((S.erase p : Finset Y) : Set Y),
      let I := finiteIdeal (S.erase p) hT
      ∃ (w : blowUp I) (hw : IsClosed ({w} : Set (blowUp I))),
        blowUpToBase I w = p ∧ (blowUpToBase I) ⁻¹' {p} = {w} ∧
        ∃ a : blowUp (finiteIdeal S hS) ≅ blowUp (quadricPointIdeal w hw),
          a.hom ≫ blowUpToBase (quadricPointIdeal w hw) ≫ blowUpToBase I = blowUpToBase (finiteIdeal S hS) := by
  let T := S.erase p
  have hT : IsClosed (T : Set Y) := closed_finset T fun q hq => hpoints q (Finset.mem_of_mem_erase hq)
  let I := finiteIdeal T hT
  let b := blowUpToBase I
  let U : Y.Opens := ⟨(T : Set Y)ᶜ, hT.isOpen_compl⟩
  have hn : p ∉ T := Finset.notMem_erase p S
  have hi : IsIso (b ∣_ U) := isIso_restrict_compl b T hT (Iso.refl _) (Category.id_comp _)
  obtain ⟨w, hw, hwp, hfib⟩ := exists_closed_lift b U p hn (hpoints p hp) hi
  let J := quadricPointIdeal p (hpoints p hp)
  have hJ : J.comap b = quadricPointIdeal w hw :=
    comap_vanishingIdeal_singleton_of_isIso_fiberToSpecResidueField b
      (isIso_fibre_of_restrict b U p hn hi) hfib (hpoints p hp) hw
  have hL : finiteIdeal S hS = I * J := by
    apply vanishingIdeal_union_eq_mul (⟨(T : Set Y), hT⟩ : Closeds Y)
      ⟨(S : Set Y), hS⟩ p (hpoints p hp) hn
    change (S : Set Y) = ((S.erase p : Finset Y) : Set Y) ∪ {p}
    rw [Set.union_singleton, ← Finset.coe_insert, Finset.insert_erase hp]
  obtain ⟨a, ha⟩ := step_over_product b I J (finiteIdeal S hS) (Iso.refl _) (Category.id_comp _)
    w hw hJ hL
  refine ⟨hT, w, hw, hwp, hfib, a.symm, ?_⟩
  change a.inv ≫ blowUpToBase (quadricPointIdeal w hw) ≫ b = _
  rw [← ha, Iso.inv_hom_id_assoc]

end DelPezzo.OrdinaryCentres
