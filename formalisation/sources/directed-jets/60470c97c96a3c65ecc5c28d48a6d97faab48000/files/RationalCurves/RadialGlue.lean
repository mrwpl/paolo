import RationalCurves.RadialDivision

/-! The local scalars of proportionality agree on intersections,
including points at which the entire block is zero. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TopologicalSpace Opposite
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u v
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3600

namespace Radial
variable {Z : Scheme.{u}} {T L : Z.Modules} [T.IsLineBundle] [L.IsLineBundle]
  {ι : Type v} (s : ι → Γ(L,⊤)) (E : ι → Γ(moduleTensor T L,⊤))

theorem factor (hs : Spans s) (h : Aligned s E) :
    ∃ t : Γ(T,⊤), ∀ i, E i = moduleTensorSection t (s i) := by
  choose U hU j hj using hs
  choose t ht using fun z => divide s E h (j z) (hj z)
  have res (z : Z) {D : Z.Opens} (a : D ≤ U z) (i : ι) :
      (moduleTensor T L).res (le_top : D ≤ ⊤) (E i) =
        moduleTensorSection (T.res a (t z)) (L.res le_top (s i)) := by
    rw [← (moduleTensor T L).res_res a le_top,ht z,Fibre.tensor_res,L.res_res]
  have hc : (⊤ : Z.Opens) ≤ iSup U := fun z _ => Opens.mem_iSup.mpr ⟨z,hU z⟩
  have comp : TopCat.Presheaf.IsCompatible T.presheaf U t := by
    intro x y
    have g := (hj x).restrict (inf_le_left : U x ⊓ U y ≤ U x)
    rw [L.res_res] at g
    exact (Block.tensor_inj g) ((res x inf_le_left (j x)).symm.trans (res y inf_le_right (j x)))
  let Q : TopCat.Sheaf Ab Z := ⟨_,T.isSheaf⟩
  obtain ⟨v,hv,-⟩ := Q.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) hc t comp
  change ∀ z, T.res le_top v = t z at hv
  let N := moduleTensor T L
  let P : TopCat.Sheaf Ab Z := ⟨_,N.isSheaf⟩
  refine ⟨v,fun i => P.eq_of_locally_eq' U ⊤ (fun _ => homOfLE le_top) hc _ _ (fun z => ?_)⟩
  change N.res (le_top : U z ≤ ⊤) _ = N.res le_top _
  rw [ht z,Fibre.tensor_res,hv]

end Radial
end
end RationalCurves.Ambient
