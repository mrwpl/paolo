import FanoThreefolds.NativeGenusTenRecognitionCofactors

/-! A change of variables for the jet filtration and congruence of its symmetric matrices. -/

open Matrix Module MvPolynomial
universe u v w
namespace FanoThreefolds.PanelE.GenusTenRecognition.Sym
open GenusBound.Products

abbrev Three (R : Type*) := Matrix (Fin 3) (Fin 3) R
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
    {S : Type w} [CommRing S] [Algebra k S]

noncomputable def action (A : Three k) (v : Vec R) : Vec R :=
  (algebraMap k R).mapMatrix A *ᵥ v

theorem action_apply (A : Three k) (v : Vec R) (i : Fin 3) :
    action A v i = ∑ j, A i j • v j := by
  simp only [action,mulVec,dotProduct,RingHom.mapMatrix_apply,Matrix.map_apply,Algebra.smul_def]

theorem action_comp (A B : Three k) (v : Vec R) : action A (action B v) = action (A*B) v := by
  simp only [action,mulVec_mulVec,map_mul]

theorem action_inv {A B : Three k} (h : A*B = 1) (v : Vec R) :
    action A (action B v) = v := by
  rw [action_comp,h,action,map_one,one_mulVec]

theorem action_map (A : Three k) (v : Vec R) (f : R →ₗ[k] S) :
    f ∘ action A v = action A (f ∘ v) := by
  funext i
  simp only [Function.comp_apply,action_apply,map_sum,map_smul]

noncomputable def planeMap (A : Three k) : PlaneRing k →ₐ[k] PlaneRing k :=
  aeval (action A (MvPolynomial.X : Vec (PlaneRing k)))

theorem planeMap_var (A : Three k) :
    planeMap A ∘ (MvPolynomial.X : Vec (PlaneRing k)) =
    action A (MvPolynomial.X : Vec (PlaneRing k)) :=
  funext (fun i => aeval_X _ i)

theorem planeMap_inv {A B : Three k} (h : A*B = 1) (x : PlaneRing k) :
    planeMap B (planeMap A x) = x := by
  have g : (planeMap B).comp (planeMap A) = AlgHom.id k (PlaneRing k) := by
    apply MvPolynomial.algHom_ext
    intro i
    have eq := action_map A (MvPolynomial.X : Vec (PlaneRing k)) (planeMap B).toLinearMap
    change planeMap B ∘ action A (MvPolynomial.X : Vec (PlaneRing k)) =
      action A (planeMap B ∘ (MvPolynomial.X : Vec (PlaneRing k))) at eq
    rw [planeMap_var,action_inv h] at eq
    change planeMap B (planeMap A (MvPolynomial.X i)) = MvPolynomial.X i
    exact (congrArg (planeMap B) (congrFun (planeMap_var A) i)).trans (congrFun eq i)
  exact DFunLike.congr_fun g x

theorem planeMap_homogeneous (A : Three k) {d : ℕ} {x : PlaneRing k}
    (h : x ∈ PlaneForms k d) : planeMap A x ∈ PlaneForms k d := by
  have linear (i : Fin 3) : IsHomogeneous (action A (MvPolynomial.X : Vec (PlaneRing k)) i) 1 := by
    change action A (MvPolynomial.X : Vec (PlaneRing k)) i ∈ PlaneForms k 1
    rw [action_apply]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (isHomogeneous_X k j)
  have hh := (show IsHomogeneous x d from h).aeval _ linear
  rw [one_mul] at hh
  exact hh

def squeeze (M : Three R) : Six R := ![M 0 0, M 0 1, M 0 2, M 1 1, M 1 2, M 2 2]

theorem mat_squeeze (M : Three R) (h : M.IsSymm) : mat (squeeze M) = M := by
  ext i j
  have e (i j) : M j i = M i j := congrFun (congrFun h i) j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · rfl
  · exact e 1 0
  · rfl
  · rfl
  · exact e 2 0
  · exact e 2 1
  · rfl

noncomputable def changeFrame (A : Three k) (y : Six R) : Six R :=
  let U := (algebraMap k R).mapMatrix A
  squeeze (U * mat y * Uᵀ)

theorem mat_changeFrame (A : Three k) (y : Six R) :
    mat (changeFrame A y) =
      (algebraMap k R).mapMatrix A * mat y * ((algebraMap k R).mapMatrix A)ᵀ := by
  apply mat_squeeze
  rw [Matrix.IsSymm,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
    (symmetric y).eq,Matrix.mul_assoc]

theorem changed_entry (A : Three k) (y : Six R) (i j : Fin 3) :
    mat (changeFrame A y) i j =
      ∑ l, ∑ r, A j l • A i r • mat y r l := by
  rw [mat_changeFrame,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [Matrix.mul_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Matrix.transpose_apply,RingHom.mapMatrix_apply,Matrix.map_apply,Algebra.smul_def]
  rw [mul_comm]

theorem slot_onto (a : Fin 6) : ∃ i j : Fin 3, slot i j = a := by
  fin_cases a
  · exact ⟨0,0,rfl⟩
  · exact ⟨0,1,rfl⟩
  · exact ⟨0,2,rfl⟩
  · exact ⟨1,1,rfl⟩
  · exact ⟨1,2,rfl⟩
  · exact ⟨2,2,rfl⟩

theorem changeFrame_mem {T : Submodule k R} (A : Three k) (y : Six R)
    (hy : ∀ i, y i ∈ T) (a : Fin 6) : changeFrame A y a ∈ T := by
  obtain ⟨i,j,rfl⟩ := slot_onto a
  change mat (changeFrame A y) i j ∈ T
  rw [changed_entry]
  exact T.sum_mem fun l _ => T.sum_mem fun r _ => T.smul_mem _ (T.smul_mem _ (hy (slot r l)))

theorem changeFrame_map (A : Three k) (y : Six R) (f : R →ₗ[k] S) :
    f ∘ changeFrame A y = changeFrame A (f ∘ y) := by
  funext a
  obtain ⟨i,j,rfl⟩ := slot_onto a
  change f (mat (changeFrame A y) i j) = mat (changeFrame A (f ∘ y)) i j
  rw [changed_entry,changed_entry]
  simp only [map_sum,map_smul,mat_apply,Function.comp_apply]

theorem changeFrame_sq (A : Three k) (x : Vec R) :
    changeFrame A (sq x) = sq (action A x) := by
  have e (v : Vec R) : mat (sq v) = vecMulVec v v := by
    ext i j
    exact mat_sq v i j
  apply mat_inj
  simp only [mat_changeFrame,e,mul_vecMulVec,vecMulVec_mul,vecMul_transpose,action]

theorem changeFrame_cof (A : Three k) (y : Six R) :
    cof (changeFrame A y) = changeFrame A.adjugateᵀ (cof y) := by
  apply mat_inj
  rw [mat_cof,mat_changeFrame,adjugate_mul_distrib,adjugate_mul_distrib,mat_changeFrame,mat_cof]
  have tr : (algebraMap k R).mapMatrix A.adjugateᵀ =
      ((algebraMap k R).mapMatrix A.adjugate)ᵀ := rfl
  rw [tr,RingHom.map_adjugate,Matrix.transpose_transpose,adjugate_transpose,Matrix.mul_assoc]

theorem changeFrame_lift (A : Three k) (s t : R) (x y : Six R) :
    changeFrame A (s • x + t • y) = s • changeFrame A x + t • changeFrame A y := by
  apply mat_inj
  simp only [mat_add,mat_smul,mat_changeFrame,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul]

end FanoThreefolds.PanelE.GenusTenRecognition.Sym
