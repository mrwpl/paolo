import RationalCurves.DirectedDirectImage

/-! Equality of two sections of S_m can be tested on any nonempty
open inside their common domain, hence on directed jets over the
regular locus. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TopologicalSpace
universe u
namespace RationalCurves.DirectImage
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

theorem line_injective {X : Scheme.{u}} [IsIntegral X] (L : X.Modules) [L.IsLineBundle]
    {U V : X.Opens} (h : V ≤ U) (hn : Nonempty V) : Function.Injective (L.res h) := by
  intro s t he
  choose W hW hx v hv using fun x : U => exists_frame_le L x.property
  let Q : TopCat.Sheaf Ab X := ⟨_,L.isSheaf⟩
  have hc : U ≤ iSup W := fun x y => Opens.mem_iSup.mpr ⟨⟨x,y⟩,hx ⟨x,y⟩⟩
  refine Q.eq_of_locally_eq' W U (fun x => homOfLE (hW x)) hc s t (fun x => ?_)
  let A := W x ⊓ V
  have ha : Nonempty A := Set.nonempty_coe_sort.mpr
    (nonempty_preirreducible_inter (W x).isOpen V.isOpen ⟨x.val,hx x⟩ (Set.nonempty_coe_sort.mp hn))
  have a : A ≤ W x := inf_le_left
  apply ((hv x).coordEquiv le_rfl).injective
  apply map_injective_of_isIntegral X (homOfLE a)
  change X.presheaf.map (homOfLE a).op ((hv x).coord le_rfl (L.res (hW x) s)) =
    X.presheaf.map (homOfLE a).op ((hv x).coord le_rfl (L.res (hW x) t))
  rw [← (hv x).coord_map,← (hv x).coord_map,L.res_res,L.res_res,
    ← L.res_res (inf_le_right : A ≤ V) h,he,L.res_res]

end
end RationalCurves.DirectImage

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

theorem detect (ℓ : ℕ) (hl : 0 < ℓ) {U V : C.Opens} (h : V ≤ U) (hn : Nonempty V) :
    Function.Injective ((P.sections ℓ).res h) := by
  letI := P.twistY_line ℓ hl
  obtain ⟨x,hx⟩ := hn
  obtain ⟨y,rfl⟩ := P.π.surjective x
  exact DirectImage.line_injective (P.twistY ℓ) (Scheme.Hom.preimage_mono P.π h) ⟨y,hx⟩

end Plot
end
end RationalCurves.Cone.Data
