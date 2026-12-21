import DelPezzo.QuadricToPlaneProposal
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.MatrixTwoTransitive
import StacksFrontier.AlgebraicGeometry.ProjBaseChange.IsIso
import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u

namespace DelPezzo

noncomputable section

variable (k : Type u) [Field k] [IsAlgClosed k]

/-- A closed point of the split quadric is represented by a section over the original field. -/
theorem exists_quadric_section_at_closedPoint
    (p : (pullback (projToSpecCoeff k 1) (projToSpecCoeff k 1) : Scheme.{u}))
    (hp : IsClosed ({p} : Set _)) :
    ∃ a : Spec (.of k) ⟶ pullback (projToSpecCoeff k 1) (projToSpecCoeff k 1),
      a ≫ pullback.fst (projToSpecCoeff k 1) (projToSpecCoeff k 1) ≫ projToSpecCoeff k 1 = 𝟙 _ ∧
      ∀ t : Spec (.of k), a t = p := by
  let l := projToSpecCoeff k 1
  letI : IsProper l := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 1
  letI : LocallyOfFiniteType (pullback.fst l l) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType)
      (IsPullback.of_hasPullback l l).flip inferInstance
  let s := pullback.fst l l ≫ l
  exact ⟨pointOfClosedPoint s p hp, pointOfClosedPoint_comp s p hp,
    pointOfClosedPoint_apply s p hp⟩

/-- An over-field automorphism of the polynomial projective line takes a given field section
to any other field section. -/
theorem exists_projectiveLine_iso_transport_section
    (a b : Spec (.of k) ⟶ AlgebraicGeometry.Proj (polyGrading k 1))
    (ha : a ≫ projToSpecCoeff k 1 = 𝟙 _) (hb : b ≫ projToSpecCoeff k 1 = 𝟙 _) :
    ∃ e : AlgebraicGeometry.Proj (polyGrading k 1) ≅ AlgebraicGeometry.Proj (polyGrading k 1),
      e.hom ≫ projToSpecCoeff k 1 = projToSpecCoeff k 1 ∧ a ≫ e.hom = b := by
  classical
  by_cases heq : a = b
  · exact ⟨Iso.refl _, by simp, by simpa using heq⟩
  let c := Stacks.AlgebraicGeometry.ProjBaseChange.polynomialComparison k 1
  let t := projectiveSpaceOverRing 1 (.of k) ↘ Spec (.of k)
  have hc : c.iso.hom ≫ projToSpecCoeff k 1 = t := c.toBase
  have hi : c.iso.inv ≫ t = projToSpecCoeff k 1 := by rw [← hc, c.iso.inv_hom_id_assoc]
  let a' := a ≫ c.iso.inv
  let b' := b ≫ c.iso.inv
  have ha' : a' ≫ t = 𝟙 _ := by simpa only [a', Category.assoc, hi] using ha
  have hb' : b' ≫ t = 𝟙 _ := by simpa only [b', Category.assoc, hi] using hb
  have hn : a' ≠ b' := fun h ↦ heq ((cancel_mono c.iso.inv).mp h)
  obtain ⟨M, hM⟩ := exists_comp_matrixToAut_hom_eq k 1 (u := a') (v := b')
    ha' hb' hn a' b' ha' hb'
  let m := (projectiveSpaceMatrixToAut k 1 M).asIso
  have ht : m.hom ≫ t = t := projectiveSpaceMatrixToAut_hom_comp_structureMorphism k 1 M
  refine ⟨c.iso.symm ≪≫ m ≪≫ c.iso, ?_, ?_⟩
  · change (c.iso.inv ≫ m.hom ≫ c.iso.hom) ≫ _ = _
    simp only [Category.assoc, hc, ht, hi]
  · change a ≫ c.iso.inv ≫ m.hom ≫ c.iso.hom = b
    calc
      _ = (a' ≫ m.hom) ≫ c.iso.hom := by simp only [a', Category.assoc]
      _ = b' ≫ c.iso.hom := congrArg (· ≫ c.iso.hom) hM
      _ = b := by simp [b']

/-- A product automorphism carrying one specified closed point to another.  The two projection
triangles record its action on the individual rulings. -/
theorem exists_quadric_factorwise_iso_of_closedPoints
    (p q : (pullback (projToSpecCoeff k 1) (projToSpecCoeff k 1) : Scheme.{u}))
    (hp : IsClosed ({p} : Set _)) (hq : IsClosed ({q} : Set _)) :
    let l := projToSpecCoeff k 1
    let P := AlgebraicGeometry.Proj (polyGrading k 1)
    ∃ (e : pullback l l ≅ pullback l l) (e₁ e₂ : P ≅ P),
      e.hom p = q ∧ e₁.hom ≫ l = l ∧ e₂.hom ≫ l = l ∧
      e.hom ≫ pullback.fst l l = pullback.fst l l ≫ e₁.hom ∧
      e.hom ≫ pullback.snd l l = pullback.snd l l ≫ e₂.hom := by
  let l := projToSpecCoeff k 1
  let f := pullback.fst l l
  let g := pullback.snd l l
  obtain ⟨a, ha, hpa⟩ := exists_quadric_section_at_closedPoint k p hp
  obtain ⟨b, hb, hqb⟩ := exists_quadric_section_at_closedPoint k q hq
  have h : f ≫ l = g ≫ l := pullback.condition
  obtain ⟨e₁, ht₁, he₁⟩ := exists_projectiveLine_iso_transport_section k (a ≫ f) (b ≫ f)
    (by simpa only [Category.assoc] using ha) (by simpa only [Category.assoc] using hb)
  obtain ⟨e₂, ht₂, he₂⟩ := exists_projectiveLine_iso_transport_section k (a ≫ g) (b ≫ g)
    ((Category.assoc a g l).trans ((congrArg (a ≫ ·) h.symm).trans ha))
    ((Category.assoc b g l).trans ((congrArg (b ≫ ·) h.symm).trans hb))
  let θ := pullback.map l l l l e₁.hom e₂.hom (𝟙 _)
    ((Category.comp_id l).trans ht₁.symm) ((Category.comp_id l).trans ht₂.symm)
  let e := asIso θ
  have h₁ : e.hom ≫ f = f ≫ e₁.hom := pullback.lift_fst _ _ _
  have h₂ : e.hom ≫ g = g ≫ e₂.hom := pullback.lift_snd _ _ _
  have he : a ≫ e.hom = b := by
    apply pullback.hom_ext
    · change (a ≫ e.hom) ≫ f = b ≫ f
      simpa only [Category.assoc, h₁] using he₁
    · change (a ≫ e.hom) ≫ g = b ≫ g
      simpa only [Category.assoc, h₂] using he₂
  refine ⟨e, e₁, e₂, ?_, ht₁, ht₂, h₁, h₂⟩
  let t := IsLocalRing.closedPoint k
  calc
    e.hom p = e.hom (a t) := congrArg (fun x ↦ e.hom x) (hpa t).symm
    _ = (a ≫ e.hom) t := (Scheme.Hom.comp_apply a e.hom t).symm
    _ = b t := congrArg (fun z : Spec (.of k) ⟶ pullback l l ↦ z t) he
    _ = q := hqb t

end

end DelPezzo
