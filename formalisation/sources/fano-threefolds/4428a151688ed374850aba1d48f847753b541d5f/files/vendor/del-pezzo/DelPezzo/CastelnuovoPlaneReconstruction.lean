import Mathlib.AlgebraicGeometry.Birational.Birational
import Mathlib.AlgebraicGeometry.PullbackCarrier
import StacksFrontier.AlgebraicGeometry.Chow.AffineBundle.PositiveRankSurjectivity
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.StandardAffineChart
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Smooth

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart

universe u

namespace DelPezzo

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private def polynomialProjectiveChart (k : Type u) [Field k] (n : ℕ)
    {ι : Type u} (e : ι ≃ Fin n) :
    AffineSpace ι (Spec (.of k)) ⟶ Proj (polyGrading k n) :=
  projectiveSpaceOver.affineChart n 0 (e.trans (finSuccAboveEquiv 0)) (Spec (.of k)) ≫
    (Stacks.AlgebraicGeometry.ProjBaseChange.polynomialComparison k n).iso.hom

private instance (k : Type u) [Field k] (n : ℕ) {ι : Type u} (e : ι ≃ Fin n) :
    IsOpenImmersion (polynomialProjectiveChart k n e) := by
  unfold polynomialProjectiveChart
  infer_instance

private instance (k : Type u) [Field k] (n : ℕ) {ι : Type u} (e : ι ≃ Fin n) :
    IsDominant (polynomialProjectiveChart k n e) :=
  ⟨(polynomialProjectiveChart k n e).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩

private theorem polynomialProjectiveChart_over (k : Type u) [Field k] (n : ℕ)
    {ι : Type u} (e : ι ≃ Fin n) :
    polynomialProjectiveChart k n e ≫ projToSpecCoeff k n =
      (AffineSpace ι (Spec (.of k)) ↘ Spec (.of k)) := by
  let c := Stacks.AlgebraicGeometry.ProjBaseChange.polynomialComparison k n
  have hc : c.iso.hom ≫ projToSpecCoeff k n =
      (projectiveSpaceOver n (Spec (.of k)) ↘ Spec (.of k)) := c.toBase
  rw [polynomialProjectiveChart, Category.assoc, hc]
  exact projectiveSpaceOver.affineChart_over _ _ _ _

/-- The standard affine chart is birational over the field to polynomial projective space. -/
theorem birationalOver_affineSpace_polynomialProjectiveSpace (k : Type u) [Field k] (n : ℕ)
    {ι : Type u} (e : ι ≃ Fin n) :
    Scheme.BirationalOver (AffineSpace ι (Spec (.of k)) ↘ Spec (.of k))
      (projToSpecCoeff k n) :=
  (polynomialProjectiveChart k n e).birationalOver _ _ (polynomialProjectiveChart_over k n e)

/-- The two standard affine-line charts give a common affine plane for the product of
two projective lines and polynomial projective two-space, over the original field. -/
theorem birationalOver_projectiveLineProduct_projectivePlane (k : Type u) [Field k] :
    Scheme.BirationalOver
      (pullback.snd (projToSpecCoeff k 1) (projToSpecCoeff k 1) ≫ projToSpecCoeff k 1)
      (projToSpecCoeff k 2) := by
  let I := ULift.{u} (Fin 1)
  let S := Spec (.of k)
  let a : AffineSpace I S ⟶ S := AffineSpace I S ↘ S
  let p := projToSpecCoeff k 1
  let c := polynomialProjectiveChart k 1 (Equiv.ulift : I ≃ Fin 1)
  have hc : c ≫ p = a := polynomialProjectiveChart_over k 1 _
  let m := pullback.map a a p p c c (𝟙 S) ((Category.comp_id a).trans hc.symm)
    ((Category.comp_id a).trans hc.symm)
  letI : IsOpenImmersion m :=
    MorphismProperty.pullbackMap (P := @IsOpenImmersion) inferInstance inferInstance hc.symm hc.symm
  letI : Smooth p := smooth_projToSpecCoeff k 1
  letI : IsDominant m := by
    have hr : Dense (Set.range c) := c.denseRange
    constructor
    change Dense (Set.range m)
    rw [show Set.range m = _ from Scheme.Pullback.range_map a a p p c c (𝟙 S)
      ((Category.comp_id a).trans hc.symm) ((Category.comp_id a).trans hc.symm)]
    exact (hr.preimage (pullback.fst p p).isOpenMap).inter_of_isOpen_left
      (hr.preimage (pullback.snd p p).isOpenMap)
      (c.isOpenEmbedding.isOpen_range.preimage (pullback.fst p p).continuous)
  let e := (AffineSpace.isPullback_map (n := I) a).isoPullback
  let t := Stacks.Chow.affineSpaceSumIso I I S
  let d := t.hom ≫ e.hom ≫ m
  have hd : d ≫ pullback.snd p p ≫ p = (AffineSpace (I ⊕ I) S ↘ S) := by
    have hm : m ≫ pullback.snd p p = pullback.snd a a ≫ c := pullback.lift_snd _ _ _
    change (t.hom ≫ e.hom ≫ m) ≫ pullback.snd p p ≫ p = _
    rw [Category.assoc, Category.assoc, ← Category.assoc m, hm, Category.assoc, hc,
      ← Category.assoc e.hom, IsPullback.isoPullback_hom_snd,
      ← Category.assoc t.hom, Stacks.Chow.affineSpaceSumIso_hom_over, AffineSpace.reindex_over]
  let e₂ : I ⊕ I ≃ Fin 2 := (Equiv.sumCongr Equiv.ulift Equiv.ulift).trans finSumFinEquiv
  exact (d.birationalOver _ _ hd).symm.trans
    (birationalOver_affineSpace_polynomialProjectiveSpace k 2 e₂)

end

end DelPezzo
