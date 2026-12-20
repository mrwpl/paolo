import FanoThreefolds.NativeGenusSixConstructionConeForms
import FanoThreefolds.NativeGenusSevenExistencePolynomialExtension
import FanoThreefolds.PanelBLinearSectionCharts
import StacksFrontier.AlgebraicGeometry.GrassmannianScheme.Smooth

open AlgebraicGeometry MvPolynomial Stacks.ProjectiveChart
open FanoThreefolds.PanelB FanoThreefolds.PanelB.Plucker
open FanoThreefolds.PanelE.GenusSeven.Existence.PolynomialExtension
universe u
namespace FanoThreefolds.PanelE.GenusSix.Existence
noncomputable section

abbrev ConeVars (b : Fin 10) := Variables.{u} b ⊕ Fin 1

def coneVarsEquiv (b : Fin 10) : ConeVars.{u} b ≃ Fin 7 :=
  (Equiv.sumCongr ((Grassmannian.chartIndexEquiv (k := 3) (n := 5) (plus b)).trans
    Equiv.ulift) (Equiv.refl (Fin 1))).trans finSumFinEquiv

private def splitIndex : Fin 10 ≃ Fin 9 ⊕ Fin 1 :=
  ((Equiv.sumComm (Fin 9) (Fin 1)).trans finSumFinEquiv).symm

private theorem split_zero : splitIndex 0 = .inr 0 := by decide
private theorem split_succ (j : Fin 9) : splitIndex j.succ = .inl j := by
  fin_cases j <;> decide

private def splitChart (k : Type u) [Field k] :
    MvPolynomial (Fin 10) k ≃ₐ[k] MvPolynomial (Fin 9) (MvPolynomial (Fin 1) k) :=
  (renameEquiv k splitIndex).trans (sumAlgEquiv k (Fin 9) (Fin 1))

private theorem split_vertex (k : Type u) [Field k] : splitChart k (X 0) = C (X 0) := by
  simp [splitChart, renameEquiv_apply, split_zero]

private theorem split_directions {k : Type u} [Field k] (p : MvPolynomial (Fin 9) k) :
    splitChart k (rename Fin.succ p) = MvPolynomial.map C p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [splitChart, renameEquiv_apply]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | mul_X f j hf =>
    rw [map_mul, map_mul, hf, map_mul, rename_X, map_X]
    simp [splitChart, renameEquiv_apply, split_succ]

private theorem merge_directions {k : Type u} [Field k] {α : Type*} (p : MvPolynomial α k) :
    (sumAlgEquiv k α (Fin 1)).symm (MvPolynomial.map C p) = rename Sum.inl p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | mul_X f j hf => rw [map_mul, map_mul, hf, map_mul, map_X, sumAlgEquiv_symm_X, rename_X]

/-- The original Plücker graph map with an independent affine vertex coordinate. -/
def coneChartMap (k : Type u) [Field k] (b : Fin 10) :
    MvPolynomial (Fin 10) k →+* MvPolynomial (ConeVars.{u} b) k :=
  (sumAlgEquiv k (Variables.{u} b) (Fin 1)).symm.toRingEquiv.toRingHom.comp
    ((extend (Fin 1) (chartMap k b)).comp (splitChart k).toRingEquiv.toRingHom)

theorem coneChartMap_surjective (k : Type u) [Field k] (b : Fin 10) :
    Function.Surjective (coneChartMap k b) :=
  (sumAlgEquiv k (Variables.{u} b) (Fin 1)).symm.surjective.comp
    ((extend_surjective (ι := Fin 1) (chartMap k b) (sectionChartMap_surjective k b)).comp
      (splitChart k).surjective)

theorem coneChartMap_C (k : Type u) [Field k] (b : Fin 10) (r : k) :
    coneChartMap k b (C r) = C r := by
  change (sumAlgEquiv k (Variables.{u} b) (Fin 1)).symm
    (extend (Fin 1) (chartMap k b) (splitChart k (C r))) = _
  have h : splitChart k (C r) = C (C r) := by simp [splitChart, renameEquiv_apply]
  rw [h, extend_C, sumAlgEquiv_symm_C_C]

theorem coneChartMap_vertex (k : Type u) [Field k] (b : Fin 10) :
    coneChartMap k b (X 0) = X (.inr 0) := by
  change (sumAlgEquiv k (Variables.{u} b) (Fin 1)).symm
    (extend (Fin 1) (chartMap k b) (splitChart k (X 0))) = _
  rw [split_vertex, extend_C, sumAlgEquiv_symm_C_X]

theorem coneChartMap_directions {k : Type u} [Field k] (b : Fin 10)
    (p : MvPolynomial (Fin 9) k) :
    coneChartMap k b (rename Fin.succ p) = rename Sum.inl (chartMap k b p) := by
  change (sumAlgEquiv k (Variables.{u} b) (Fin 1)).symm
    (extend (Fin 1) (chartMap k b) (splitChart k (rename Fin.succ p))) = _
  rw [split_directions, extend_map, merge_directions]

theorem dehom_cone_directions {k : Type u} [Field k] (b : Fin 10)
    (p : MvPolynomial (Fin 10) k) :
    dehomCoeff k b.succ (rename Fin.succ p) = rename Fin.succ (dehomCoeff k b p) := by
  have maps : (dehomCoeff k b.succ).comp (rename (R := k) Fin.succ).toRingHom =
      (rename (R := k) Fin.succ).toRingHom.comp (dehomCoeff k b) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [RingHom.comp_apply, dehomCoeff_eq_aeval]
    · intro j
      change dehomCoeff k b.succ (rename Fin.succ (X j)) = rename Fin.succ (dehomCoeff k b (X j))
      rw [rename_X]
      by_cases eqj : j = b
      · subst j
        rw [dehomCoeff_X_self, dehomCoeff_X_self, map_one]
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq eqj
        rw [← Fin.succ_succAbove_succ, dehomCoeff_X_succAbove, dehomCoeff_X_succAbove, rename_X]
  exact RingHom.congr_fun maps p

/-- The entire kernel consists of the five dehomogenized cone equations. -/
theorem coneChartMap_kernel (k : Type u) [Field k] (b : Fin 10) :
    RingHom.ker (coneChartMap k b) = Ideal.span (Set.range fun i : Fin 5 =>
      dehomCoeff k b.succ (coneQuadric k i).val) := by
  let e := (splitChart k).toRingEquiv.toRingHom
  let z := (sumAlgEquiv k (Variables.{u} b) (Fin 1)).symm
  let h := extend (Fin 1) (chartMap k b)
  let I := Ideal.span (Set.range fun i : Fin 5 => dehomCoeff k b.succ (coneQuadric k i).val)
  have ker : RingHom.ker (coneChartMap k b) = (RingHom.ker h).comap e := by
    ext p
    change z (h (e p)) = 0 ↔ h (e p) = 0
    rw [map_eq_zero_iff z z.injective]
  have image : RingHom.ker h = I.map e := by
    dsimp only [h, I]
    rw [ker_extend, chartMap_kernel, plucker_chartKernel, Ideal.map_span, Ideal.map_span,
      ← Set.range_comp, ← Set.range_comp]
    apply congrArg Ideal.span
    apply congrArg Set.range
    funext i
    change MvPolynomial.map C (dehomCoeff k b (pluckerQuadrics k i).val) =
      splitChart k (dehomCoeff k b.succ (rename Fin.succ (pluckerQuadrics k i).val))
    rw [dehom_cone_directions, split_directions]
  rw [ker, image]
  exact Ideal.comap_map_of_bijective e (splitChart k).bijective

/-- Eleven normalized homogeneous coordinates on the seven-variable chart. -/
def coneVector (k : Type u) [Field k] (b : Fin 10) :
    Fin 11 → MvPolynomial (ConeVars.{u} b) k :=
  Fin.cases (X (.inr 0)) fun j => rename Sum.inl (matrixMinors (universal k b) j)

theorem coneVector_pivot (k : Type u) [Field k] (b : Fin 10) :
    coneVector k b b.succ = 1 := by
  simp [coneVector, matrixMinors, universal, Grassmannian.plucker_chartMatrix_self]

theorem coneChartMap_dehom_X (k : Type u) [Field k] (b : Fin 10) (j : Fin 11) :
    coneChartMap k b (dehomCoeff k b.succ (X j)) = coneVector k b j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · have h : dehomCoeff k b.succ (X 0) = X 0 := by
      simpa only [Fin.succ_succAbove_zero] using dehomCoeff_X_succAbove k b.succ 0
    simp [h, coneChartMap_vertex, coneVector]
  · have h := dehom_cone_directions b (X (R := k) i)
    rw [rename_X] at h
    have minor : chartMap k b (dehomCoeff k b (X i)) = matrixMinors (universal k b) i := by
      simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X] using
        DFunLike.congr_fun (chartMap_dehom k b) (X i)
    rw [h, coneChartMap_directions, minor]
    simp [coneVector]

theorem map_coneVector {k K : Type u} [Field k] [Field K] (φ : k →+* K) (b : Fin 10) :
    MvPolynomial.map φ ∘ coneVector k b = coneVector K b := by
  let ψ := MvPolynomial.map (σ := Variables.{u} b) φ
  have mat : (universal k b).map ψ = universal K b := by
    have h := (Grassmannian.chartMatrix_map (k := 3) (n := 5) (plus b) ψ
      (X (R := k))).symm
    exact h.trans (congrArg (Grassmannian.chartMatrix (k := 3) (n := 5) (plus b))
      (funext fun i => MvPolynomial.map_X φ i))
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [coneVector]
  · simp only [Function.comp_apply, coneVector, Fin.cases_succ, MvPolynomial.map_rename]
    change rename Sum.inl (ψ (Grassmannian.plucker (universal k b) (plus i))) =
      rename Sum.inl (Grassmannian.plucker (universal K b) (plus i))
    rw [← Grassmannian.plucker_map, mat]

end
end FanoThreefolds.PanelE.GenusSix.Existence
