import RationalCurves.DegreeTensor
import RationalCurves.DensityOfSections
import RationalCurves.SplittingNear

/-! A nonzero section has nonnegative degree. Tensoring an
injection with the dual of its source gives such a section. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection AlgebraicGeometry.Divisors
universe u
namespace RationalCurves.CurveDegree
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

variable {K : Type u} [Field K] (C : AlgebraicGeometry.Proj.SchemeOver K)
  [IsIntegral C.scheme] [IsNoetherian C.scheme] [IsProper C.toBase]
  (hC : topologicalKrullDim C.scheme ≤ 1)
  (M N : C.scheme.Modules) [M.IsLineBundle] [N.IsLineBundle]

open CategoryTheory.MonoidalCategory

theorem germ_nonzero (s : Γ(M,⊤)) (hs : s ≠ 0) :
    M.presheaf.germ ⊤ (genericPoint C.scheme) (by simp) s ≠ 0 := by
  intro h
  apply hs
  let x := genericPoint C.scheme
  obtain ⟨W,hw,j,_,e⟩ := M.presheaf.germ_eq x (show x ∈ ⊤ from trivial)
    (show x ∈ ⊤ from trivial) s 0 (h.trans (map_zero _).symm)
  exact DirectImage.line_injective M (leOfHom j) ⟨x,hw⟩ e

theorem nonnegative (s : Γ(M,⊤)) (hs : s ≠ 0) :
    0 ≤ deg C hC M := by
  let P := presentation C M _ (germ_nonzero C M s hs)
  rw [value C hC M P]
  exact LineSectionCartierNonnegative.degree_nonneg hC s P

theorem monotone (t : M ⟶ N) [Mono t] : deg C hC M ≤ deg C hC N := by
  let O : C.scheme.Modules := SheafOfModules.unit C.scheme.ringCatSheaf
  obtain ⟨e⟩ := SheafOfModules.IsLineBundle.tensor_dual_iso M
  let F := tensorRight (dual M)
  have : F.IsEquivalence := isEquivalence_tensorRight_of_isLineBundle (dual M)
  let ψ : O ⟶ Scheme.Modules.tensor N (dual M) :=
    e.inv ≫ (tensorIsoTensorObj M (dual M)).hom ≫ F.map t ≫
      (tensorIsoTensorObj N (dual M)).inv
  have : Mono ψ := by unfold ψ; infer_instance
  have hu : ψ.app ⊤ (1 : Γ(C.scheme,⊤)) ≠ 0 := by
    intro he
    apply one_ne_zero (α := Γ(C.scheme,⊤))
    exact Pfaffian.injective_section ψ ⊤ (he.trans (map_zero (Pfaffian.linearSection ψ ⊤)).symm)
  have h := nonnegative C hC _ _ hu
  rw [add,dual_degree] at h
  omega

end
end RationalCurves.CurveDegree
