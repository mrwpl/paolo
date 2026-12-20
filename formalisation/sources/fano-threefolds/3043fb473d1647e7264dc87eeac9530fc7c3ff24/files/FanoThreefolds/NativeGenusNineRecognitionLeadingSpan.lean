import FanoThreefolds.NativeGenusNineRecognitionLeadingKernel
import FanoThreefolds.NativeGenusNineRecognitionAdjugateGraph

open Module MvPolynomial Matrix
open FanoThreefolds.PanelB.LinearSection
universe u v
namespace FanoThreefolds.PanelE.GenusNineRecognition.Sym
open GenusBound.Products

variable {k : Type u} [Field k] {D : Type v} [CommRing D] [IsDomain D]

private theorem scaled_adjoint (b l : Six D) (δ : D) (nz : δ ≠ 0)
    (eq : mat b * mat l = δ • (1 : Matrix (Fin 3) (Fin 3) D)) :
    cubic l ≠ 0 ∧ cubic l • b = δ • cof l := by
  constructor
  · intro zero
    have h := congrArg Matrix.det eq
    rw [Matrix.det_mul,← cubic_eq,← cubic_eq,zero,mul_zero,Matrix.det_smul,Matrix.det_one,
      mul_one,Fintype.card_fin] at h
    exact pow_ne_zero 3 nz h.symm
  apply mat_inj
  have h := congrArg (fun m => m * mat (cof l)) eq
  change mat b * mat l * mat (cof l) = (δ • (1 : Matrix (Fin 3) (Fin 3) D)) * mat (cof l) at h
  rw [Matrix.mul_assoc,mul_cof,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.one_mul] at h
  rw [mat_smul,mat_smul]
  exact h

theorem independent_adjoint [Algebra k D] (b l : Six D) (δ : D) (nz : δ ≠ 0)
    (eq : mat b * mat l = δ • (1 : Matrix (Fin 3) (Fin 3) D)) (ind : LinearIndependent k b) :
    LinearIndependent k (cof l) := by
  obtain ⟨ne,h⟩ := scaled_adjoint b l δ nz eq
  let g := LinearMap.mulLeft k (cubic l)
  have inj : Function.Injective g := fun _ _ e => mul_left_cancel₀ ne e
  have li : LinearIndependent k (cubic l • b) := ind.map' g (LinearMap.ker_eq_bot.mpr inj)
  rw [h] at li
  exact LinearIndependent.of_comp (LinearMap.mulLeft k δ) li

private theorem span_action {V : Type v} [AddCommGroup V] [Module k V]
    (T : Vec k →ₗ[k] Six k) (x : Vec V) (inj : Function.Injective T) :
    Submodule.span k (Set.range x) ≤ Submodule.span k (Set.range (act T x)) := by
  obtain ⟨P,hP⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have eq : act P (act T x) = x := by
    apply vector_ext (k:=k)
    intro f
    rw [act_dual,act_dual]
    exact LinearMap.congr_fun hP _
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [← congrFun eq i]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self t))

theorem span_of_cof (l : Six (PlaneForms k 1))
    (li : LinearIndependent k (cof (fun i => (l i).val))) :
    Submodule.span k (Set.range l) = ⊤ := by
  let x : Basis (Fin 3) k (PlaneForms k 1) := variableBasis k 2
  let M : Matrix (Fin 6) (Fin 3) k := Matrix.of fun i j => x.repr (l i) j
  let T := M.mulVecLin
  have e : act T x = l := by
    funext i
    change (∑ j, M.mulVecLin (Pi.single j 1) i • x j) = l i
    simp only [row_mulVec]
    exact x.sum_repr (l i)
  let j := (PlaneForms k 1).subtype
  have eq : act T (j ∘ x) = (fun i => (l i).val) :=
    (act_map T x j).trans (congrArg (fun y => j ∘ y) e)
  have sur : Function.Surjective (cofactorAction T) := by
    apply act_surjective _ (sq (j ∘ x))
    rw [act_cofactor,eq]
    exact li
  have inj : Function.Injective (cofactorAction T) := LinearMap.injective_iff_surjective.mpr sur
  have ti : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have z : sq v = 0 := by
      apply inj
      rw [cofactor_scalar,hv,cof_zero,map_zero]
    funext i
    have zero := congrArg (fun w => mat w i i) z
    change mat (sq v) i i = (0 : k) at zero
    rw [mat_sq] at zero
    exact or_self_iff.mp (mul_eq_zero.mp zero)
  have inc := span_action T x ti
  rw [x.span_eq,e] at inc
  exact top_unique inc

theorem leading_span (b : Six (PlaneRing k)) (l : Six (PlaneForms k 1))
    (δ : PlaneRing k) (ind : LinearIndependent k b) (nb : cof b ≠ 0) (nl : l ≠ 0)
    (eq : mat b * mat (fun i => (l i).val) = δ • (1 : Matrix (Fin 3) (Fin 3) (PlaneRing k))) :
    δ ≠ 0 ∧ Submodule.span k (Set.range l) = ⊤ := by
  have nz : δ ≠ 0 := by
    intro z
    rw [z,zero_smul] at eq
    have h := leading_kernel b _ ind nb (fun i => (l i).property) eq
    exact nl (funext fun i => Subtype.ext (congrFun h i))
  exact ⟨nz,span_of_cof l (independent_adjoint b _ δ nz eq ind)⟩

end FanoThreefolds.PanelE.GenusNineRecognition.Sym
