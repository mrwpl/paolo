import RationalCurves.GeometricRank
import MiyaokaMori.AlgebraicGeometry.Modules.Flat.SaturatedLineSubsheaf
import MiyaokaMori.AlgebraicGeometry.Modules.LocallyFree.FrameTrivialization

/-! A vector-bundle germ on an integral scheme is detected at the
generic point. A bundle of constant rank one is a line bundle. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MiyaokaMori.DualPullback
universe u
namespace RationalCurves.Primitive
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {X : Scheme.{u}} (E : X.Modules)

theorem line (b : BundleRank E 1) : E.IsLineBundle := by
  apply (isLineBundle_iff_exists_frame E).mpr
  intro x
  obtain ⟨A,hA,⟨e⟩⟩ := b x
  refine ⟨A,hA,e.basis A le_rfl 0,fun W h => ?_⟩
  rw [e.compat]
  let c := e.basis W h
  constructor
  · intro a b hab
    have hh := congrArg (c.coord 0) (show a • c 0 = b • c 0 from hab)
    simpa [Module.Basis.coord_apply] using hh
  · intro s
    refine ⟨c.repr s 0,?_⟩
    exact (Fintype.sum_unique (fun j => c.repr s j • c j)).symm.trans (c.sum_repr s)

variable [IsIntegral X] [E.IsLocallyFree] [E.IsFiniteType]

theorem detect (x : X) : Function.Injective (moduleStalkToGenericFiber X E x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v
  obtain ⟨U,I,hI,e,hx,he⟩ := exists_frame E x
  obtain ⟨W,hW,hy,s,rfl⟩ := E.presheaf.exists_le_germ_eq v hx
  rw [moduleStalkToGenericFiber_germ]
  intro hz
  let hη : genericPoint X ∈ W := ((genericPoint_spec X).specializes trivial).mem_open W.isOpen hy
  obtain ⟨V,hV,j,_,hv⟩ := E.presheaf.germ_eq (genericPoint X) hη hη s 0
    (hz.trans (map_zero (E.presheaf.germ W _ hη).hom).symm)
  have : Nonempty V := ⟨⟨_,hV⟩⟩
  have hs : s = 0 := by
    apply (frameEquiv he hW).symm.injective
    funext i
    apply map_injective_of_isIntegral X j
    change resO (leOfHom j) (coords he hW s i) = resO (leOfHom j) (coords he hW 0 i)
    rw [← coords_res,← coords_res]
    exact congrArg (fun z : Γ(E,V) => coords he ((leOfHom j).trans hW) z i) hv
  rw [hs,map_zero]

end
end RationalCurves.Primitive
