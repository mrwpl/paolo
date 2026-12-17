import FanoThreefolds.NativeGenusSevenConstructionAssembly
import FanoThreefolds.NativeGenusSevenConstructionGrassmannianPoints

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.GenusSeven.Orthogonal
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The literal ten quadrics, with their original embedding in half-spin
projective space, represent the connected positive split orthogonal
Grassmannian component. The comparison specifies all test schemes and
records the conventional intersection-parity test in every field chart. -/
theorem spinorIdeal_identifies_positive_orthogonal_grassmannian (k : Type u) [Field k] [CharZero k] :
    ∃ (J : (Grassmannian.schemeOver 5 10 (Spec (.of k))).IdealSheafData)
      (e : (spinorIdeal k).subscheme ≅ J.subscheme)
      (j : J.subscheme ⟶ AlgebraicGeometry.Proj (polyGrading k 15)),
      e.hom ≫ J.subschemeι = spinorToGrassmannian k ∧
      e.hom ≫ j = (spinorIdeal k).subschemeι ∧ IsClosedImmersion j ∧
      J.subschemeι ≫ (Grassmannian.schemeOver.over 5 10 (Spec (.of k))).hom = j ≫ projToSpecCoeff k 15 ∧
      IsIntegral J.subscheme ∧
      (∃ x : Spec (.of k) ⟶ J.subscheme, x ≫ J.subschemeι =
        intoGrassmannianOver (𝟙 (Spec (.of k))) (evenMask 0)
          (graphChart (evenMask 0) (fun _ => 0))) ∧
      (∀ (T : Scheme.{u}) (p : T ⟶ Grassmannian.schemeOver 5 10 (Spec (.of k))),
        IsEvenIsotropicFamily p ↔ ∃ q : T ⟶ J.subscheme, q ≫ J.subschemeι = p) ∧
      ∀ (K : Type u) [Field K] [CharZero K] (s : Spec (.of K) ⟶ Spec (.of k))
        (c : Fin 5 ↪ Fin 10) (y : Spec (.of K) ⟶ columnChart c),
        (∃ q : Spec (.of K) ⟶ J.subscheme, q ≫ J.subschemeι = chartPointOver s c y) ↔
        TotallyIsotropic (fieldChartMatrix K c y) ∧
          Even (Module.finrank K ↥(rowIntersectionWithSecondPlane (fieldChartMatrix K c y))) := by
  obtain ⟨J,e,fac,test⟩ := exists_even_orthogonal_closed_subscheme k
  let j := e.inv ≫ (spinorIdeal k).subschemeι
  have jfac : e.hom ≫ j = (spinorIdeal k).subschemeι := by
    dsimp only [j]
    rw [←Category.assoc,e.hom_inv_id,Category.id_comp]
  letI : IsIntegral (spinorIdeal k).subscheme := Spinor.ambient_integral k
  refine ⟨J,e,j,fac,jfac,inferInstanceAs (IsClosedImmersion (e.inv ≫ (spinorIdeal k).subschemeι)),
    ?_,IsIntegral.of_isIso e.hom,?_,test,?_⟩
  · apply (cancel_epi e.hom).mp
    rw [←Category.assoc,fac,←Category.assoc,jfac]
    exact spinorToGrassmannian_over k
  · obtain ⟨g,hg,_,_⟩ := lift_even_graph (𝟙 (Spec (.of k))) 0 (fun _ => 0)
    exact ⟨g ≫ e.hom,(Category.assoc _ _ _).trans ((congrArg (g ≫ ·) fac).trans hg)⟩
  · intro K _ _ s c y
    exact (factors_over_iso_iff e J.subschemeι (spinorToGrassmannian k) fac
      (chartPointOver s c y)).trans (fieldPoint_spinor_iff s c y)

end
end FanoThreefolds.PanelE.GenusSeven.Orthogonal
