import RationalCurves.UntwistSections
import MiyaokaMori.AlgebraicGeometry.Modules.LocallyFree.FrameTrivialization

/-! Descent data for the bundle twisted by an invertible sheaf. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Module Opposite
open scoped TensorProduct
universe u
namespace RationalCurves.Twist
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2900

variable {X : Scheme.{u}} {M L : X.Modules} {U A B V : X.Opens} {r : ℕ}
  (b : BundleFrame M U (Fin r)) (l : LineChart L U)

def basis (a : A ≤ U) : Basis (Fin r) Γ(X,A) Γ(moduleTensor M L,A) :=
  (b.basis A a).map (remove b l a).symm

theorem basis_apply (a : A ≤ U) (i : Fin r) :
    basis b l a i = moduleTensorSection (b.basis A a i) (l.generator a) := by
  apply (remove b l a).injective
  rw [basis, Basis.map_apply, LinearEquiv.apply_symm_apply, remove_pure,
    l.coord_generator, one_smul]

def frame : BundleFrame (moduleTensor M L) U (Fin r) where
  basis _ a := basis b l a
  compat a h i := by
    rw [basis_apply, basis_apply]
    refine (moduleTensorSection_restrict (homOfLE h) _ _).trans ?_
    change moduleTensorSection (M.res h _) (L.res h _) = _
    rw [b.compat,l.generator_res]

def chart {x : Γ(L,U)} (hf : IsFrame L U x) : LineChart L U where
  coord _ a := hf.coordEquiv a
  compat a h s := hf.coord_map h a s

def subchart (h : A ≤ U) : LineChart L A where
  coord _ a := l.coord _ (a.trans h)
  compat a d s := l.compat (a.trans h) d s

theorem common [L.IsLineBundle] (hr : BundleRank M r) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ RankOn M U r ∧ Nonempty (LineChart L U) := by
  obtain ⟨U,hx,hb⟩ := hr x
  obtain ⟨V,h,hxV,t,ht⟩ := exists_frame_le L hx
  exact ⟨V,hxV,hb.mono h,⟨chart ht⟩⟩

theorem rank [L.IsLineBundle] (hr : BundleRank M r) :
    BundleRank (moduleTensor M L) r := by
  intro x
  obtain ⟨U,hx,⟨c⟩,⟨t⟩⟩ := common (L := L) hr x
  exact ⟨U,hx,⟨frame c t⟩⟩

end
end RationalCurves.Twist
