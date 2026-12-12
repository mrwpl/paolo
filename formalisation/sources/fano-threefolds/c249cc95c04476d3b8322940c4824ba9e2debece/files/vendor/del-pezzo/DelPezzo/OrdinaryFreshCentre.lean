import DelPezzo.OrdinaryCurveExclusion
import DelPezzo.OrdinaryDescent
import DelPezzo.OrdinaryDisjointTower
import DelPezzo.QuadricRulingTransport

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.ResolutionOfSurfaces (pointBlowUp pointBlowUpToBase)
open MMP.Threefold.Resolution (isProjective_blowUpToBase_vanishingIdeal_singleton_and_isMinusOneCurve)

universe u

namespace DelPezzo.OrdinaryCentres

/-- Blowing up a finite reduced union of closed points preserves the surface hypotheses.
Remove one point and use the presentation with that point blown up last. -/
theorem finiteBlowup_isSurface {k : Type u} [Field k] [IsAlgClosed k] {P : Scheme.{u}}
    (s : P ⟶ Spec (.of k)) (hP : IsSmoothProjectiveIntegralSurface s) (S : Finset P) :
    ∀ (hc : IsClosed (S : Set P)), (∀ p ∈ S, IsClosed ({p} : Set P)) →
      IsSmoothProjectiveIntegralSurface (blowUpToBase (finiteIdeal S hc) ≫ s) := by
  classical
  refine Finset.strongInductionOn (p := fun A =>
    ∀ (hc : IsClosed (A : Set P)), (∀ p ∈ A, IsClosed ({p} : Set P)) →
      IsSmoothProjectiveIntegralSurface (blowUpToBase (finiteIdeal A hc) ≫ s)) S ?_
  intro A ih hc hpoints
  by_cases empty : A = ∅
  · subst A
    haveI : IsIso (blowUpToBase (finiteIdeal ∅ hc)) :=
      isIso_blowUpToBase_of_support_eq_empty _
        ((Scheme.IdealSheafData.coe_support_vanishingIdeal _).trans Finset.coe_empty)
    exact smoothProjectiveIntegralSurface_of_iso (asIso (blowUpToBase (finiteIdeal ∅ hc))) s hP
  · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨hT, w, hw, _, _, a, ha⟩ := remove_point A hc hpoints p hp
    let b := blowUpToBase (finiteIdeal (A.erase p) hT)
    have hB : IsSmoothProjectiveIntegralSurface (b ≫ s) :=
      ih (A.erase p) (Finset.erase_ssubset hp) hT
        (fun q hq => hpoints q (Finset.mem_of_mem_erase hq))
    have hW := smoothProjectiveIntegralSurface_pointBlowUp (b ≫ s) hB w hw
    have hA := smoothProjectiveIntegralSurface_of_iso a _ hW
    have he : a.hom ≫ pointBlowUpToBase hw ≫ b = blowUpToBase (finiteIdeal A hc) := ha
    have eqS : a.hom ≫ pointBlowUpToBase hw ≫ b ≫ s = blowUpToBase (finiteIdeal A hc) ≫ s := by
      exact (congrArg (a.hom ≫ ·) (Category.assoc (pointBlowUpToBase hw) b s).symm).trans
        ((Category.assoc a.hom (pointBlowUpToBase hw ≫ b) s).symm.trans (congrArg (· ≫ s) he))
    exact eqS ▸ hA

/-- Over any base, the inverse isomorphism of the two point blowups commutes with the
structure morphisms when the identified centres correspond. -/
private theorem pointBlowup_inverseIso_over {W V P : Scheme.{u}} (a : W ≅ V)
    (g : W ⟶ P) (r : V ⟶ P) (ha : a.hom ≫ r = g)
    (w : W) (hw : IsClosed ({w} : Set W)) (hv : IsClosed ({a.hom w} : Set V)) :
    ∃ j : pointBlowUp hv ≅ pointBlowUp hw,
      j.hom ≫ pointBlowUpToBase hw ≫ g = pointBlowUpToBase hv ≫ r := by
  obtain ⟨i, hi⟩ := exists_quadricPointBlowup_iso_of_iso a w (a.hom w) hw hv rfl
  let i' : pointBlowUp hw ≅ pointBlowUp hv := i
  have hi' : i'.hom ≫ pointBlowUpToBase hv = pointBlowUpToBase hw ≫ a.hom := hi
  refine ⟨i'.symm, i'.inv_comp_eq.mpr ?_⟩
  symm
  calc
    i'.hom ≫ pointBlowUpToBase hv ≫ r = (i'.hom ≫ pointBlowUpToBase hv) ≫ r :=
      (Category.assoc ..).symm
    _ = (pointBlowUpToBase hw ≫ a.hom) ≫ r := congrArg (· ≫ r) hi'
    _ = pointBlowUpToBase hw ≫ g := (Category.assoc ..).trans (congrArg (pointBlowUpToBase hw ≫ ·) ha)

/-- If the next point blowup is del Pezzo, its centre cannot map to a member of the
preceding reduced finite centre. This uses the actual fibre over the specified member. -/
theorem image_not_mem_prior_centres {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {W P : Scheme.{u}} (s : P ⟶ Spec (.of k)) (hP : IsSmoothProjectiveIntegralSurface s)
    (g : W ⟶ P) (hW : IsSmoothProjectiveIntegralSurface (g ≫ s))
    (S : Finset P) (hc : IsClosed (S : Set P)) (hpoints : ∀ p ∈ S, IsClosed ({p} : Set P))
    (e : W ≅ blowUp (finiteIdeal S hc)) (he : e.hom ≫ blowUpToBase _ = g)
    (w : W) (hw : IsClosed ({w} : Set W))
    (ample : IntrinsicAnticanonicalAmple (pointBlowUpToBase hw ≫ g ≫ s)) : g w ∉ S := by
  classical
  intro hp
  obtain ⟨hT, t, ht, _, hfibre, a, ha⟩ := remove_point S hc hpoints (g w) hp
  let b := blowUpToBase (finiteIdeal (S.erase (g w)) hT)
  let sB := b ≫ s
  have hB : IsSmoothProjectiveIntegralSurface sB :=
    finiteBlowup_isSurface s hP _ hT (fun z hz => hpoints z (Finset.mem_of_mem_erase hz))
  let A : W ≅ pointBlowUp ht := e ≪≫ a
  let r := pointBlowUpToBase ht ≫ b
  have ha' : a.hom ≫ r = blowUpToBase (finiteIdeal S hc) := ha
  have hA : A.hom ≫ r = g :=
    (Category.assoc e.hom a.hom r).trans ((congrArg (e.hom ≫ ·) ha').trans he)
  let q := A.hom w
  have hq : IsClosed ({q} : Set (pointBlowUp ht)) := by
    simpa only [q, Set.image_singleton] using A.hom.isClosedMap ({w} : Set W) hw
  have hqMap : b (pointBlowUpToBase ht q) = g w := congrArg (fun f : W ⟶ P => f w) hA
  have hqAt : pointBlowUpToBase ht q = t := by
    have mem : pointBlowUpToBase ht q ∈ b ⁻¹' ({g w} : Set P) := hqMap
    have fibre : b ⁻¹' ({g w} : Set P) = {t} := hfibre
    rw [fibre] at mem
    exact mem
  obtain ⟨j, hj⟩ := pointBlowup_inverseIso_over A g r hA w hw hq
  let sr := pointBlowUpToBase hw ≫ g ≫ s
  have hsr : IsSmoothProjectiveIntegralSurface sr :=
    smoothProjectiveIntegralSurface_pointBlowUp (g ≫ s) hW w hw
  have ha'up := intrinsicAnticanonicalAmple_of_iso j sr hsr ample
  have hjfield : j.hom ≫ sr = pointBlowUpToBase hq ≫ pointBlowUpToBase ht ≫ sB := by
    simpa only [sr, sB, r, Category.assoc] using congrArg (· ≫ s) hj
  have ampleQ : IntrinsicAnticanonicalAmple (pointBlowUpToBase hq ≫ pointBlowUpToBase ht ≫ sB) :=
    hjfield ▸ ha'up
  have hV := smoothProjectiveIntegralSurface_pointBlowUp sB hB t ht
  letI : Smooth sB := hB.2.1
  obtain ⟨_, _, _, _, _, _, F, _, hsupport, hminus⟩ :=
    isProjective_blowUpToBase_vanishingIdeal_singleton_and_isMinusOneCurve sB hB.1.toIsVariety hB.2.2 ht
  have hqF : q ∈ F.support := by
    rw [hsupport]
    exact hqAt
  exact point_notMem_minusOne_support_of_pointBlowUp_ample
    (pointBlowUpToBase ht ≫ sB) hV q hq ampleQ F hminus hqF

end DelPezzo.OrdinaryCentres
