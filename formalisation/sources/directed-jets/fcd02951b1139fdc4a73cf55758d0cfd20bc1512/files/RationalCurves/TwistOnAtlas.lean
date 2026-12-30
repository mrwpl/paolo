import RationalCurves.RelativeTwist
import MiyaokaMori.AlgebraicGeometry.Modules.Tensor.ModulesTensorUnitIso
import MiyaokaMori.AlgebraicGeometry.Modules.Ample.AmpleLineBundle
import MiyaokaMori.AlgebraicGeometry.Modules.LineBundle.NonvanishingLocusIsoInvariant
import MiyaokaMori.AlgebraicGeometry.Proj.Twist.Stacks01mw

/-! Ampleness on an affine chart: every point lies on the nonvanishing
locus of a degree d section, and this is the actual affine basic open.
Compare the degree-one proof in the pinned geometry library,
`ProjectiveQuasiProjectiveProper.lean`. Here the equal-degree cover
comes from powers of the actual coordinates. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
namespace RationalCurves.WeightedAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

variable {X : Scheme.{u}} {S : X.GradedAffineAlgebra} {σ : Type u} {w : σ → ℕ}
  (P : S.WeightedPolynomialAtlas w) (hw : ∀ i, 0 < w i) (i : P.I)

open Scheme.Modules

theorem absolute_ample {A σ : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (G : ℕ → σ) [GradedRing G] [CompactSpace (Proj G)]
    (d : ℕ) (hd : 0 < d) [(Proj.twist G d).IsLineBundle]
    (h : ∀ x : Proj G, ∃ f ∈ G d, x ∈ Proj.basicOpen G f) :
    IsAmple (Proj.twist G d) := by
  let L := Proj.twist G (d : ℤ)
  let e : tensorPow L 1 ≅ L := unitTensorIso L
  refine ⟨inferInstance,fun x => ?_⟩
  obtain ⟨f,hf,hx⟩ := h x
  let s : Γ(L,⊤) := Proj.twistSection G f hf
  let t := e.inv.app ⊤ s
  have et : e.hom.app ⊤ t = s := by
    unfold t
    rw [← ConcreteCategory.comp_apply,← Scheme.Modules.Hom.comp_app,Iso.inv_hom_id]
    rfl
  have hl : L.nonvanishingLocus s = Proj.basicOpen G f := by
    ext y
    change y ∈ L.nonvanishingLocus s ↔ y ∈ Proj.basicOpen G f
    rw [mem_nonvanishingLocus]
    exact Proj.not_isZeroAt_twistSection_iff_of_exists_mem_basicOpen G f hf y (h y)
  refine ⟨1,Nat.one_pos,t,?_,?_⟩
  · rw [← mem_nonvanishingLocus_iso e t x,et,hl]
    exact hx
  · rw [← nonvanishingLocus_iso e t,et,hl]
    exact Proj.isAffineOpen_basicOpen G f hf hd

theorem chart_ample [Finite σ] (d : ℕ) (hd : ∀ j, w j ∣ d) (h : 0 < d) :
    letI := tw_line P i d hd h
    IsAmple (Proj.twist (S.grading (P.chart i)) d) := by
  have := tw_line P i d hd h
  have := finite P i
  have : CompactSpace (Proj (S.grading (P.chart i))) :=
    QuasiCompact.compactSpace_of_compactSpace (Proj.toSpecZero (S.grading (P.chart i)))
  exact absolute_ample _ _ h (exists_same_degree P i d hd)

end
end RationalCurves.WeightedAtlas
