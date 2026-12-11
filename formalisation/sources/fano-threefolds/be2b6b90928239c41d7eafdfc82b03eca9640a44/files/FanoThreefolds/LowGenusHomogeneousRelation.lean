import FanoThreefolds.LowGenusChartEquation
import FanoThreefolds.LowGenusCenteredQuadrics
import FanoThreefolds.PanelBLinearSubstitution

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelB.LinearSection (substitution substitution_X substitution_C)
universe u
namespace FanoThreefolds.PanelE.QuadricNet

attribute [local instance] MvPolynomial.gradedAlgebra

theorem translate_dehom_centered_substitution {k : Type u} [Field k] {n : ℕ}
    (j : Fin (n+2)) (c : Fin (n+1) → k) (a : MvPolynomial (Fin (n+1)) k) :
    translate c (dehomCoeff k j (substitution (centeredHyperplane j c) a)) = a := by
  let S := MvPolynomial (Fin (n+1)) k
  let σ := substitution (centeredHyperplane j c)
  let D := dehomCoeff k j
  have dc (r : k) : D (C r) = C r := by
    change dehomCoeff k j _ = _
    rw [dehomCoeff_eq_aeval,aeval_C,MvPolynomial.algebraMap_eq]
  have eq : ((translate c).toRingHom.comp D).comp σ.toRingHom = RingHom.id S := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change translate c (D (substitution (centeredHyperplane j c) (C r))) = C r
      rw [substitution_C,dc,translate,aeval_C,MvPolynomial.algebraMap_eq]
    · intro l
      change translate c (D (substitution (centeredHyperplane j c) (X l))) = X l
      rw [substitution_X,centeredHyperplane_val,D.map_sub,D.map_mul,dc,dehomCoeff_X_succAbove,
        dehomCoeff_X_self,mul_one,map_sub (translate c) (X l) (C (c l))]
      simp only [translate,aeval_X,aeval_C,MvPolynomial.algebraMap_eq,add_sub_cancel_right]
  exact DFunLike.congr_fun eq a

/-- Lift a centred affine relation on a genuine projective chart to an equation
on the whole integral closed image. A sum of two products is preserved over k. -/
theorem lift_centered_lowRank {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsClosedImmersion i] (j : Fin 7)
    [Nonempty (subschemeChart i j)] (c : Fin 6 → k)
    (Q : polyGrading k 5 2) (nz : Q ≠ 0)
    (vanishes : letI := (projectionChartCoefficients (i ≫ projToSpecCoeff k 6) (subschemeChart i j)).hom.toAlgebra
      aeval (centeredImageCoords i j c) Q.val = 0)
    (l : Fin 4 → polyGrading k 5 1)
    (eq : Q.val = (l 0).val*(l 1).val + (l 2).val*(l 3).val) :
    ∃ F : polyGrading k 6 2, F.val ≠ 0 ∧ PanelG.RegularCut.equationIdeal F ≤ i.ker ∧
      ∃ b : Fin 4 → polyGrading k 6 1, F.val = (b 0).val*(b 1).val + (b 2).val*(b 3).val := by
  letI := (projectionChartCoefficients (i ≫ projToSpecCoeff k 6) (subschemeChart i j)).hom.toAlgebra
  let σ := substitution (centeredHyperplane j c)
  let F : polyGrading k 6 2 := ⟨σ Q.val,σ.map_mem Q.property⟩
  let b (a : Fin 4) : polyGrading k 6 1 := ⟨σ (l a).val,σ.map_mem (l a).property⟩
  have inverse : translate c (dehomCoeff k j F.val) = Q.val :=
    translate_dehom_centered_substitution j c Q.val
  refine ⟨F,?_,(equationIdeal_le_iff_chart i j F).2 ?_,b,?_⟩
  · intro zero
    apply nz
    apply Subtype.ext
    simpa only [Submodule.coe_zero,zero,map_zero] using inverse.symm
  · rw [← centered_eval_translate i j c (dehomCoeff k j F.val),inverse]
    exact vanishes
  · change σ Q.val = σ (l 0).val * σ (l 1).val + σ (l 2).val * σ (l 3).val
    rw [eq,map_add,map_mul,map_mul]

end FanoThreefolds.PanelE.QuadricNet
