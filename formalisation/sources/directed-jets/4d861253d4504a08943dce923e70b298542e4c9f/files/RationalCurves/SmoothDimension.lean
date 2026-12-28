import MiyaokaMori.AlgebraicGeometry.Modules.Differentials.RelativeDifferentialsLocallyFree

/-! On an integral source, smoothness already supplies the dimension
parameter used in the étale coordinate construction. Every nonempty
chart contains the generic point, so its differential rank is forced. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

theorem smooth_dimension {X S : Scheme.{u}} [IsIntegral X] (p : X ⟶ S) [Smooth p] :
    SmoothOfRelativeDimension (rankAtStalk (Omega p) (genericPoint X)) p := by
  have := Omega_isQuasicoherent p
  constructor
  intro x
  obtain ⟨W,hW,U,hU,hx,e,hp⟩ := Smooth.exists_isStandardSmooth p x
  refine ⟨W,hW,U,hU,hx,e,?_⟩
  letI := (p.appLE W U e).hom.toAlgebra
  have : Algebra.IsStandardSmooth Γ(S,W) Γ(X,U) := hp
  have : Nonempty U := ⟨⟨x,hx⟩⟩
  have : Nontrivial Γ(X,U) := Scheme.component_nontrivial X U
  have hη := ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨x,trivial,hx⟩
  let Z := Omega_appIso p hW hU e
  have he := rankAtStalk_of_free_affine_sections_at (Omega p) _ _ hU hη
    (Module.Free.of_equiv Z.symm) (Module.Finite.equiv Z.symm) Z.finrank_eq
  rw [he]
  exact (Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth _).mpr
    (Module.finrank_eq_rank ..).symm

end RationalCurves
