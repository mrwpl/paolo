import RationalCurves.CommonGenericPoint
import MiyaokaMori.AlgebraicGeometry.Varieties.Points.ReducedInducedSubschemeIntegral

/-! The reduced closure of the directed jets in the ambient bundle,
before removing any of the special fibres. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Cone.Data
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3400
open Jets
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) (f : C ⟶ X)

namespace Plot
variable {d f} {n r k : ℕ} (P : d.Plot f n r k)

variable [IsIntegral C] [NeZero k]

def total := (d.projective f k).left.pointClosure P.center

def ι : P.total ⟶ (d.projective f k).left :=
  (d.projective f k).left.pointClosureι P.center

def π : P.total ⟶ C := P.ι ≫ (d.projective f k).hom

instance integral_total : IsIntegral P.total :=
  Scheme.isIntegral_pointClosure P.center

instance immersion : IsClosedImmersion P.ι := by
  unfold ι Scheme.pointClosureι
  infer_instance

instance proper : IsProper P.π := by
  unfold π
  infer_instance

theorem support : Set.range P.ι = closure {P.center} := by
  let T : TopologicalSpace.Closeds (d.projective f k).left := ⟨closure {P.center},isClosed_closure⟩
  exact (Scheme.IdealSheafData.range_subschemeι (Scheme.IdealSheafData.vanishingIdeal T)).trans
    (Scheme.IdealSheafData.coe_support_vanishingIdeal T)

theorem range_free (Q : d.Plot f n r k) : Set.range Q.includeFree ⊆ Set.range P.ι := by
  rw [P.support,P.same Q,← Set.image_univ,← Q.dense_point]
  exact (image_closure_subset_closure_image Q.includeFree.continuous).trans
    (by rw [Set.image_singleton]; exact le_rfl)

theorem closure_free (Q : d.Plot f n r k) : closure (Set.range Q.includeFree) = Set.range P.ι := by
  apply Set.Subset.antisymm
  · exact closure_minimal (P.range_free Q) P.ι.isClosedEmbedding.isClosed_range
  · rw [P.support,P.same Q]
    exact closure_mono (Set.singleton_subset_iff.mpr ⟨Q.point,rfl⟩)

theorem in_open (U : C.Opens) (h : Nonempty U) :
    (d.projective f k).hom P.center ∈ U := by
  obtain ⟨x,hx⟩ := nonempty_preirreducible_inter P.site.toOpens.isOpen U.isOpen
    (Set.nonempty_coe_sort.mp P.inhabited) (Set.nonempty_coe_sort.mp h)
  obtain ⟨A,ha,hu,hx',_,_⟩ := exists_affine_frame_le (d.curveLine f)
    (p := x) (U := P.site.toOpens ⊓ U) hx
  let Q := P.shrink ⟨A,ha⟩ (hu.trans inf_le_left) ⟨x,hx'⟩
  rw [P.same Q]
  exact (hu.trans inf_le_right) Q.mem_base

instance dominant : IsDominant P.π := by
  constructor
  apply dense_iff_inter_open.mpr
  intro U ho hn
  exact ⟨_,P.in_open ⟨U,ho⟩ (Set.nonempty_coe_sort.mpr hn),genericPoint P.total,
    congrArg (fun x => (d.projective f k).hom x) (Scheme.pointClosureι_genericPoint P.center)⟩

theorem onto_base : Surjective P.π := inferInstance

end Plot
end
end RationalCurves.Cone.Data
