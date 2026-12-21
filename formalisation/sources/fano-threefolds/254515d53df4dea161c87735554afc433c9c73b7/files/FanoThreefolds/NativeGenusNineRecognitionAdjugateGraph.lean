import FanoThreefolds.NativeGenusNineRecognitionBlockRecovery

open Module MvPolynomial
universe u v w s t
namespace FanoThreefolds.PanelE.GenusNineRecognition.Sym
open GenusBound.Products

variable {k : Type u} [Field k] {r : Seven k →ₗ[k] PlaneForms k 2}
  {V : Type v} [AddCommGroup V] [Module k V]
  {W : Type w} [AddCommGroup W] [Module k W]
  {R : Type s} [CommRing R] [IsDomain R] [Algebra k R]
  {D : Type t} [CommRing D] [IsDomain D] [Algebra k D]

structure Graph (z : R) (b l : Six R) (w : R) : Prop where
  cof_b : cof b = z • l
  cof_l : cof l = w • b
  mix : mat b * mat l = (z*w) • (1 : Matrix (Fin 3) (Fin 3) R)
  det_b : cubic b = z^2 * w

private theorem diagonal {z : R} {b l : Six R} (nz : z ≠ 0) (eq : cof b = z • l) :
    let h := (mat b * mat l) 0 0
    mat b * mat l = h • (1 : Matrix (Fin 3) (Fin 3) R) ∧ cubic b = z*h := by
  intro h
  have e := mul_cof b
  rw [eq,mat_smul,Matrix.mul_smul] at e
  have d : cubic b = z*h := by
    have h0 := congrArg (fun m : Matrix (Fin 3) (Fin 3) R => m 0 0) e
    simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one] using h0.symm
  refine ⟨?_,d⟩
  rw [d,← smul_smul] at e
  ext i j
  exact mul_left_cancel₀ nz (congrArg (fun m : Matrix (Fin 3) (Fin 3) R => m i j) e)

private theorem diagonal_zero {x y : Six D} {t : D} (rank : cof x = 0)
    (eq : mat x * mat y = t • (1 : Matrix (Fin 3) (Fin 3) D)) : t = 0 := by
  have van : (mat x).det = 0 := by
    have h := mul_cof x
    rw [rank,mat_zero,Matrix.mul_zero] at h
    rw [← cubic_eq]
    simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one,Matrix.zero_apply]
      using (congrArg (fun m : Matrix (Fin 3) (Fin 3) D => m 0 0) h).symm
  have det := congrArg Matrix.det eq
  rw [Matrix.det_mul,van,zero_mul,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin] at det
  exact eq_zero_of_pow_eq_zero det.symm

def entry (μ : V →ₗ[k] V →ₗ[k] W) (b l : Six V) (i j : Fin 3) :=
  ∑ p, μ (mat b i p) (mat l p j)

theorem entry_read (μ : V →ₗ[k] V →ₗ[k] W) (A : V →ₗ[k] R) (B : W →ₗ[k] R)
    (mul : ∀ x y, B (μ x y) = A x * A y) (b l : Six V) (i j : Fin 3) :
    B (entry μ b l i j) = (mat (A ∘ b) * mat (A ∘ l)) i j := by
  simp only [entry,map_sum,mul,Matrix.mul_apply,mat_apply,Function.comp_apply]

theorem entry_read_diag (μ : V →ₗ[k] V →ₗ[k] W) (A : V →ₗ[k] R) (B : W →ₗ[k] R)
    (mul : ∀ x y, B (μ x y) = A x * A y) (b l : Six V) (w : W) :
    mat (A ∘ b) * mat (A ∘ l) = B w • (1 : Matrix (Fin 3) (Fin 3) R) ↔
    ∀ i j, B (entry μ b l i j) = B (if i = j then w else 0) := by
  rw [← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [entry_read μ A B mul,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases h : i = j <;> simp [h]

theorem graph_of_trace {z w : R} {b l : Six R} (nz : z ≠ 0) (eq : cof b = z • l)
    (h : (mat b * mat l) 0 0 = z * w) : Graph z b l w := by
  obtain ⟨mix,det⟩ := diagonal nz eq
  rw [h] at mix det
  rw [← mul_assoc,← pow_two] at det
  refine ⟨eq,?_,mix,det⟩
  have c := cof_cof b
  rw [eq,cof_smul,det,← smul_smul] at c
  funext i
  exact mul_left_cancel₀ (pow_ne_zero 2 nz) (congrFun c i)

theorem complete_graph (μ : V →ₗ[k] V →ₗ[k] W)
    (A : V →ₗ[k] R) (B : W →ₗ[k] R) (ia : Function.Injective A) (ib : Function.Injective B)
    (mul : ∀ x y, B (μ x y) = A x * A y)
    {z : V} {d : V →ₗ[k] D} {h : W →ₗ[k] D} (pr : PrimeReading μ z d h)
    (nz : z ≠ 0) (b l : Six V) (eq : cof (A ∘ b) = A z • (A ∘ l)) :
    ∃ w : V, Graph (A z) (A ∘ b) (A ∘ l) (A w) := by
  have ne := (map_ne_zero_iff A ia).mpr nz
  have rank : cof (d ∘ b) = 0 := by
    funext i
    have cut : minor μ b i = μ z (l i) := ib
      ((minor_read μ A B mul b i).trans ((congrFun eq i).trans (mul z (l i)).symm))
    change cof (d ∘ b) i = 0
    rw [← minor_read μ d h pr.prod,cut,pr.prod,pr.vanish,zero_mul]
  let t := entry μ b l 0 0
  have value : B t = (mat (A ∘ b) * mat (A ∘ l)) 0 0 := entry_read μ A B mul b l 0 0
  have mix := (diagonal ne eq).1
  rw [← value] at mix
  have vanished : h t = 0 := by
    apply diagonal_zero (y:=d ∘ l) rank
    apply (entry_read_diag μ d h pr.prod b l t).mpr
    intro i j
    exact congrArg h (ib ((entry_read_diag μ A B mul b l t).mp mix i j))
  obtain ⟨w,hw⟩ := pr.divide t vanished
  refine ⟨w,graph_of_trace ne eq ?_⟩
  exact value.symm.trans ((congrArg B hw.symm).trans ((mul w z).trans (mul_comm _ _)))

end FanoThreefolds.PanelE.GenusNineRecognition.Sym
