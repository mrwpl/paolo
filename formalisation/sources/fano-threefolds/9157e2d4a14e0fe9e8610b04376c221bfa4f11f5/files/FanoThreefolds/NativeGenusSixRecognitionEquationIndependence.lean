import FanoThreefolds.NativeGenusSixRecognitionEquationReadings

/-! Value and first-order translations test the polynomial relations
before restriction to the threefold. Four coefficients are detected by the
independent double sections, and the last two by the two rows. -/

open Module MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelB.LinearSection (One restrictForm)

universe u v
namespace FanoThreefolds.PanelE.GenusSixRecognition.PluckerFrame
open Presentation
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
  {V : Submodule k R} {ρ : R →ₐ[k] k} {f : Frame ρ} (P : PluckerFrame V f)
  {L : One k 7 →ₗ[k] R} {z : R} {b : Fin 11 → One k 7} {F : polyGrading k 10 2}

private theorem read_combination (e : ∀ i, L (b i) = P.coordinates z i)
    (a : Fin 6 → k) (rel : ∑ i, a i • six b F i = 0) (H : R →ₗ[k] R) :
    let r := PanelB.Plucker.five (H ∘ P.entries)
    a 0 • onForms (H.comp L) (restrictForm b F).val +
      (a 1 • r 0 + a 2 • r 1 + a 3 • r 2 + a 4 • r 3 + a 5 • r 4) = 0 := by
  have v : ∑ i, a i • onForms (H.comp L) (six b F i).val = 0 := by
    have h := congrArg (fun g : polyGrading k 7 2 => onForms (H.comp L) g.val) rel
    simpa only [Submodule.coe_sum,Submodule.coe_smul,Submodule.coe_zero,map_zero,map_sum,
      map_smul] using h
  rw [Fin.sum_univ_succ] at v
  simp only [six,Fin.cons_zero,Fin.cons_succ,P.read_cone e H] at v
  rw [Fin.sum_univ_five] at v
  exact v

set_option maxHeartbeats 550000 in
private theorem mark_test (i : Fin 5) :
    PanelB.Plucker.five (perturb ρ.toLinearMap ∘ P.entries) i =
      ![P.y 3,-P.y 2,P.y 1,0,0] i := by
  have u (j) := first_fixed (P.left.mem j)
  have t (j) := first_fixed (P.right.mem j)
  have y (j) := first_fixed (orderSpace_anti V ρ (by decide : 1 ≤ 2) (P.basis.doubles j))
  have eq : PanelB.Plucker.five (perturb ρ.toLinearMap ∘ P.entries) i =
      PanelB.Plucker.five P.entries i + ![P.y 3,-P.y 2,P.y 1,0,0] i := by
    fin_cases i <;> simp [PanelB.Plucker.five,entries,u,t,y,P.translated_pivot] <;> ring
  rw [eq,P.five,zero_add]

private theorem first_coefficients (a : Fin 6 → k)
    (h : a 0 • P.y 0 +
      (a 1 • P.y 3 + a 2 • (-P.y 2) + a 3 • P.y 1 + a 4 • (0 : R) + a 5 • (0 : R)) = 0) :
    a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 := by
  let r : Fin 4 → k := ![a 0,a 3,-a 2,a 1]
  have sum : ∑ i, r i • P.y i = 0 := by
    rw [Fin.sum_univ_four]
    change a 0 • P.y 0 + a 3 • P.y 1 + (-a 2) • P.y 2 + a 1 • P.y 3 = 0
    rw [← h]
    simp only [neg_smul,smul_neg,smul_zero]
    abel
  have z := Fintype.linearIndependent_iff.mp P.basis.independent r sum
  exact ⟨z 0,z 3,neg_eq_zero.mp (show -a 2 = 0 from z 2),z 1⟩

private theorem read_rows (H : R →ₗ[k] R) :
    PanelB.Plucker.five (H ∘ P.entries) 3 = ∑ i, H (P.U i) * H (P.tail i) ∧
    PanelB.Plucker.five (H ∘ P.entries) 4 = ∑ i, H (P.T i) * H (P.tail i) := by
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  change H (P.U 0) * H (P.y 1) - H (P.U 1) * H (-P.y 2) + H (P.U 2) * H (P.y 3) = _ ∧
    H (P.T 0) * H (P.y 1) - H (P.T 1) * H (-P.y 2) + H (P.T 2) * H (P.y 3) = _
  simp only [map_neg,mul_neg,sub_neg_eq_add] <;> exact ⟨rfl,rfl⟩

private theorem increment (u : R →ₗ[k] k) (van : ∀ i, u (P.tail i) = 0)
    (Z : Fin 3 → R) (row : ∑ i, Z i * P.tail i = 0) :
    ∑ i, perturb u (Z i) * perturb u (P.tail i) = ∑ i, u (Z i) • P.tail i := by
  simp only [perturb_eq,van,map_zero,add_zero,add_mul,Finset.sum_add_distrib,row,zero_add,
    Algebra.smul_def]

variable [CharZero k]

private theorem row_coefficients (a b : k)
    (rel : ∀ H : R →ₗ[k] R,
      a • PanelB.Plucker.five (H ∘ P.entries) 3 +
        b • PanelB.Plucker.five (H ∘ P.entries) 4 = 0) : a = 0 ∧ b = 0 := by
  have point (p : Fin 3 → k) (i : Fin 3) :
      a * aeval p (P.A i) + b * aeval p (P.B i) = 0 := by
    let E : PlaneRing k →ₗ[k] k := (aeval p).toLinearMap
    let u := E.comp (f.lead 1)
    have van (j) : u (P.tail j) = 0 :=
      (congrArg E (f.lead_high 1 (P.tail_mem j).2)).trans (map_zero E)
    have left : ∑ j, P.U j * P.tail j = 0 := P.left.relation.trans (zero_smul _ _)
    have right : ∑ j, P.T j * P.tail j = 0 := P.right.relation.trans (zero_smul _ _)
    have h := rel (perturb u)
    obtain ⟨r,s⟩ := P.read_rows (perturb u)
    rw [r,s,P.increment u van P.U left,P.increment u van P.T right] at h
    let c (j) := a * u (P.U j) + b * u (P.T j)
    have sum : ∑ j, c j • P.tail j = 0 := by
      simpa only [c,add_smul,Finset.smul_sum,smul_smul,Finset.sum_add_distrib] using h
    have hi := Fintype.linearIndependent_iff.mp P.tail_independent c sum i
    unfold c u at hi
    rw [LinearMap.comp_apply,LinearMap.comp_apply,P.left.leading,P.right.leading] at hi
    exact hi
  have pol (i) : C a * P.A i + C b * P.B i = 0 := by
    apply MvPolynomial.funext
    intro p
    have v : aeval p (C a * P.A i + C b * P.B i) = 0 := by
      rw [map_add,map_mul,map_mul,aeval_C,aeval_C,Algebra.algebraMap_self_apply,
        Algebra.algebraMap_self_apply]
      exact point p i
    exact v.trans (map_zero (eval p)).symm
  have ea : C a * signedMinors P.A P.B 0 = 0 := by
    change C a * (P.A 1 * P.B 2 - P.A 2 * P.B 1) = 0
    linear_combination P.B 2 * pol 1 - P.B 1 * pol 2
  have eb : C b * signedMinors P.A P.B 0 = 0 := by
    change C b * (P.A 1 * P.B 2 - P.A 2 * P.B 1) = 0
    linear_combination P.A 1 * pol 2 - P.A 2 * pol 1
  have nz := P.rows.independent.ne_zero 0
  exact ⟨MvPolynomial.C_injective (Fin 3) k
    (((mul_eq_zero.mp ea).resolve_right nz).trans (map_zero _).symm),
    MvPolynomial.C_injective (Fin 3) k
    (((mul_eq_zero.mp eb).resolve_right nz).trans (map_zero _).symm)⟩

/-- All six equations are independent on the seven-plane. -/
theorem six_independent (e : ∀ i, L (b i) = P.coordinates z i)
    (test : onForms ((perturb ρ.toLinearMap).comp L) (restrictForm b F).val = P.y 0) :
    LinearIndependent k (six b F) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a rel
  have read := P.read_combination e a rel
  have mark := read (perturb ρ.toLinearMap)
  simp only [test,P.mark_test] at mark
  obtain ⟨h0,h1,h2,h3⟩ := P.first_coefficients a mark
  have rest (H : R →ₗ[k] R) :
      a 4 • PanelB.Plucker.five (H ∘ P.entries) 3 +
        a 5 • PanelB.Plucker.five (H ∘ P.entries) 4 = 0 := by
    simpa only [h0,h1,h2,h3,zero_smul,zero_add] using read H
  obtain ⟨h4,h5⟩ := P.row_coefficients (a 4) (a 5) rest
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

end FanoThreefolds.PanelE.GenusSixRecognition.PluckerFrame
