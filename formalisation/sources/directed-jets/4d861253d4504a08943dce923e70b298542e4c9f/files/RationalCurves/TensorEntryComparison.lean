import RationalCurves.GlueBlockEntry

/-! The global section recovers each coefficient in any local frame.
In particular, no injectivity of pullback of sections is assumed. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3700

open TopologicalSpace Opposite
namespace Block

theorem tensor_inj {Y : Scheme.{u}} {M N : Y.Modules} [M.IsLineBundle]
    {W : Y.Opens} {s : Γ(N,W)} (hs : IsFrame N W s) :
    Function.Injective (fun t : Γ(M,W) => moduleTensorSection t s) := by
  intro t u e
  choose A hA hx v hv using fun x : W => exists_frame_le M x.property
  have hc : W ≤ iSup A := fun x y => Opens.mem_iSup.mpr ⟨⟨x,y⟩,hx ⟨x,y⟩⟩
  let Q : TopCat.Sheaf Ab Y := ⟨_,M.isSheaf⟩
  refine Q.eq_of_locally_eq' A W (fun x => homOfLE (hA x)) hc t u (fun x => ?_)
  apply (Fibre.tensor_bij (hv x) hs le_rfl (hA x)).injective
  exact (Fibre.tensor_res (hA x) t s).symm.trans
    ((congrArg ((moduleTensor M N).res (hA x)) e).trans (Fibre.tensor_res (hA x) u s))

variable {C : Scheme.{u}} {L : C.Modules} [L.IsLineBundle] {k r : ℕ}
  {U V A B : C.Opens} {x : Γ(L,U)} {y : Γ(L,V)}
  (h : IsFrame L U x) (a : A ≤ U)
  (q : Fin k) (I : Fin (size q) → Fin r)
variable {Z : Scheme.{u}} (j : Z ⟶ (space L k r).left) {D E : Z.Opens}
    (l : D ≤ (j ≫ (space L k r).hom) ⁻¹ᵁ A)

theorem piece_zero :
    piece h a q I j l = 0 ↔ entry h a q I j l = 0 := by
  let g := j ≫ (space L k r).hom
  let t := pullbackSectionsOn g L A D l (L.res a x)
  have ht : IsFrame ((Scheme.Modules.pullback g).obj L) D t := Cone.frame_on L l (h.restrict a)
  unfold piece
  constructor
  · intro e
    exact tensor_inj (isFrame_framePow ht (size q)) (e.trans (moduleTensorSection_zero_left _).symm)
  · intro e
    rw [e,moduleTensorSection_zero_left]

theorem entry_zero (e : component q I j = 0) : entry h a q I j l = 0 := by
  apply (piece_zero h a q I j l).mp
  rw [← component_on h a q I j l,e]
  exact map_zero ((line q j).presheaf.map (homOfLE (le_top : D ≤ ⊤)).op).hom

end Block
end
end RationalCurves.Ambient
