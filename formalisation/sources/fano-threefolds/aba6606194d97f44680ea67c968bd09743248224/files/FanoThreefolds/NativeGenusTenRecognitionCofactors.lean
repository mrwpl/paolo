import FanoThreefolds.NativeGenusTenRecognitionPencil

/-! A symmetric lift of the Veronese system and its six cofactor equations. -/

open Matrix Module MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusTenRecognition
open GenusBound.Products

namespace Sym

def slot (i j : Fin 3) : Fin 6 :=
  (![![0, 1, 2], ![1, 3, 4], ![2, 4, 5]] : Matrix (Fin 3) (Fin 3) (Fin 6)) i j

abbrev Vec (R : Type*) := Fin 3 → R
abbrev Six (R : Type*) := Fin 6 → R

def mat {R : Type*} (x : Six R) : Matrix (Fin 3) (Fin 3) R :=
  fun i j => x (slot i j)

theorem mat_apply {R : Type*} (x : Six R) (i j : Fin 3) : mat x i j = x (slot i j) := rfl

theorem symmetric {R : Type*} (x : Six R) : (mat x).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem mat_inj {R : Type*} : Function.Injective (mat (R := R)) := by
  intro x y eq
  funext j
  have h (a b : Fin 3) : mat x a b = mat y a b := congrFun (congrFun eq a) b
  fin_cases j
  · exact h 0 0
  · exact h 0 1
  · exact h 0 2
  · exact h 1 1
  · exact h 1 2
  · exact h 2 2

variable {R : Type*} [CommRing R]

@[simp] theorem mat_zero : mat (0 : Six R) = 0 := rfl
@[simp] theorem mat_add (x y : Six R) : mat (x + y) = mat x + mat y := rfl
@[simp] theorem mat_sub (x y : Six R) : mat (x - y) = mat x - mat y := rfl
@[simp] theorem mat_smul (a : R) (x : Six R) : mat (a • x) = a • mat x := rfl

def sq (x : Vec R) : Six R :=
  ![x 0*x 0,x 0*x 1,x 0*x 2,x 1*x 1,x 1*x 2,x 2*x 2]

def cof (x : Six R) : Six R :=
  ![x 3*x 5-x 4*x 4,x 2*x 4-x 1*x 5,x 1*x 4-x 2*x 3,
    x 0*x 5-x 2*x 2,x 1*x 2-x 0*x 4,x 0*x 3-x 1*x 1]

def cubic (x : Six R) := x 0*x 3*x 5 + 2*x 1*x 2*x 4 -
    x 0*x 4*x 4 - x 3*x 2*x 2 - x 5*x 1*x 1

theorem mat_sq (x : Vec R) (i j : Fin 3) : mat (sq x) i j = x i*x j := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact mul_comm _ _

theorem mat_cof (x : Six R) : mat (cof x) = (mat x).adjugate := by
  rw [adjugate_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat_apply,slot,cof] <;> ring

theorem cubic_eq (x : Six R) : cubic x = (mat x).det := by
  rw [det_fin_three]
  simp [cubic,mat_apply,slot]
  ring

theorem cof_cof (x : Six R) : cof (cof x) = cubic x • x := by
  apply mat_inj
  rw [mat_cof,mat_cof,adjugate_adjugate',mat_smul,cubic_eq]
  simp

theorem mul_cof (x : Six R) : mat x * mat (cof x) = cubic x • (1 : Matrix (Fin 3) (Fin 3) R) := by
  rw [mat_cof,cubic_eq,mul_adjugate]

theorem cof_mul (x : Six R) : mat (cof x) * mat x = cubic x • (1 : Matrix (Fin 3) (Fin 3) R) := by
  rw [mat_cof,cubic_eq,adjugate_mul]

theorem cubic_cof (x : Six R) : cubic (cof x) = (cubic x)^2 := by
  rw [cubic_eq,mat_cof,det_adjugate,cubic_eq] <;> rfl

@[simp] theorem cof_zero : cof (0 : Six R) = 0 := by
  funext i
  fin_cases i <;> simp [cof]

@[simp] theorem cof_sq (v : Vec R) : cof (sq v) = 0 := by
  funext i
  fin_cases i <;> simp [cof,sq] <;> ring

theorem cof_smul (a : R) (x : Six R) : cof (a • x) = a^2 • cof x := by
  funext i
  fin_cases i <;> simp [cof] <;> ring

theorem cof_pencil (x y : Six R) (a : R) :
    cof (x + a • y) = cof x + a • (cof (x+y) - cof x - cof y) + a^2 • cof y := by
  funext i
  fin_cases i <;> simp [cof] <;> ring

theorem cof_map {S : Type*} [CommRing S] (f : R →+* S) (x : Six R) :
    cof (f ∘ x) = f ∘ (cof x) := by
  funext i
  fin_cases i <;> simp [cof]

theorem cubic_map {S : Type*} [CommRing S] (f : R →+* S) (x : Six R) :
    cubic (f ∘ x) = f (cubic x) := by
  have two : f 2 = 2 := by
    rw [← one_add_one_eq_two (R := R),map_add,map_one,one_add_one_eq_two]
  simp [cubic,two]

variable {k : Type u} [Field k]

theorem sq_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (v : Vec R) :
    (fun i => f (sq v i)) = sq (fun i => f (v i)) := by
  funext i
  fin_cases i <;> simp [sq]

theorem sq_total (a : Six k) (h : ∀ v : Vec k, ∑ i, a i * sq v i = 0) : a = 0 := by
  have h0 : a 0 = 0 := by simpa [sq,Fin.sum_univ_succ] using h ![1,0,0]
  have h3 : a 3 = 0 := by simpa [sq,Fin.sum_univ_succ] using h ![0,1,0]
  have h5 : a 5 = 0 := by simpa [sq,Fin.sum_univ_succ] using h ![0,0,1]
  funext i
  change a i = 0
  fin_cases i
  · exact h0
  · simpa [sq,Fin.sum_univ_succ,h0,h3] using h ![1,1,0]
  · simpa [sq,Fin.sum_univ_succ,h0,h5] using h ![1,0,1]
  · exact h3
  · simpa [sq,Fin.sum_univ_succ,h3,h5] using h ![0,1,1]
  · exact h5

theorem sq_independent (a : Six k)
    (h : ∑ i, a i • sq (MvPolynomial.X : Vec (MvPolynomial (Fin 3) k)) i = 0) : a = 0 := by
  apply sq_total
  intro v
  have hh := congrArg (aeval v) h
  rw [map_sum,map_zero] at hh
  have ev (i : Fin 6) : aeval v (sq (MvPolynomial.X : Vec (MvPolynomial (Fin 3) k)) i) =
      sq v i := by
    fin_cases i <;> simp [sq,aeval_X]
  simp only [map_smul,ev,smul_eq_mul] at hh
  exact hh


theorem sq_mem (i : Fin 6) :
    sq (MvPolynomial.X : Vec (PlaneRing k)) i ∈ PlaneForms k 2 := by
  have h (a b : Fin 3) := (isHomogeneous_X k a).mul (isHomogeneous_X k b)
  fin_cases i
  · exact h 0 0
  · exact h 0 1
  · exact h 0 2
  · exact h 1 1
  · exact h 1 2
  · exact h 2 2

theorem sq_basis :
    Submodule.span k (Set.range (sq (MvPolynomial.X : Vec (PlaneRing k)))) = PlaneForms k 2 := by
  letI : Module.Finite k (PlaneForms k 2) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 3) k 2)
  have dim : finrank k (PlaneForms k 2) = 6 := by
    rw [PlaneForms,finrank_homogeneousSubmodule,Fintype.card_fin]
    decide
  have ind : LinearIndependent k (sq (MvPolynomial.X : Vec (PlaneRing k))) :=
    Fintype.linearIndependent_iff.mpr fun a h i => congrFun (sq_independent a h) i
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i,rfl⟩
    exact sq_mem i
  rw [finrank_span_eq_card ind,Fintype.card_fin,dim]

end Sym

open Sym
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R] {V : Submodule k R}
  {J : Jets V}

/-- The lifted six forms above the squares on the plane, and the two
coefficient matrices for the linear syzygies of the pencil. -/
structure Frame (P : Pencil J) where
  y : Six R
  L : Six R
  N : Six R
  ym : ∀ i, y i ∈ J.U
  lm : ∀ i, L i ∈ J.U
  nm : ∀ i, N i ∈ J.U
  read_y : ∀ i, J.r2 (y i) = Sym.sq (MvPolynomial.X : Vec (PlaneRing k)) i
  lifted : ∀ i, cof y i = P.s * L i + P.t * N i

theorem frame_exists [IsDomain R] (P : Pencil J) (prim : Primitive V) : Nonempty (Frame P) := by
  choose y ym hy using fun i : Fin 6 => J.onto _ (sq_mem i)
  have mem (i : Fin 6) : cof y i ∈ J.U * J.U := by
    have h (a b c d : Fin 6) : y a * y b - y c * y d ∈ J.U * J.U :=
      Submodule.sub_mem _ (Submodule.mul_mem_mul (ym a) (ym b))
        (Submodule.mul_mem_mul (ym c) (ym d))
    fin_cases i
    · exact h 3 5 4 4
    · exact h 2 4 1 5
    · exact h 1 4 2 3
    · exact h 0 5 2 2
    · exact h 1 2 0 4
    · exact h 0 3 1 1
  have zero (i : Fin 6) : J.read2 (cof y i) = 0 := by
    have eq : J.read2 (cof y i) = cof (Sym.sq (MvPolynomial.X : Vec (PlaneRing k))) i := by
      have h (a b c d : Fin 6) :
          J.read2 (y a * y b - y c * y d) =
            J.r2 (y a) * J.r2 (y b) - J.r2 (y c) * J.r2 (y d) := by
        rw [map_sub, J.mul2 (ym a) (ym b), J.mul2 (ym c) (ym d)]
      simp only [hy] at h
      fin_cases i
      · exact h 3 5 4 4
      · exact h 2 4 1 5
      · exact h 1 4 2 3
      · exact h 0 5 2 2
      · exact h 1 2 0 4
      · exact h 0 3 1 1
    exact eq.trans (congrFun (cof_sq _) i)
  choose L lm N nm lift using fun i => P.lift prim (mem i) (zero i)
  exact ⟨⟨y,L,N,ym,lm,nm,hy,lift⟩⟩

namespace Frame

variable {P : Pencil J} (F : Frame P)

theorem independent : LinearIndependent k F.y := by
  apply Fintype.linearIndependent_iff.mpr
  intro a h
  have e := congrArg J.r2 h
  simp only [map_sum,map_smul,F.read_y,map_zero] at e
  exact fun i => congrFun (sq_independent a e) i

theorem mat_y : mat (J.r2 ∘ F.y) =
    mat (Sym.sq (MvPolynomial.X : Vec (PlaneRing k))) :=
  congrArg mat (funext F.read_y)

theorem matrix_lift : mat (cof F.y) = P.s • mat F.L + P.t • mat F.N := by
  ext i j
  exact F.lifted (slot i j)

theorem span : J.U ≤ Submodule.span k (Set.range F.y) ⊔ Submodule.span k {P.s,P.t} := by
  intro x hx
  have inc : Submodule.span k (Set.range F.y) ≤ J.U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact F.ym i
  have q : J.r2 x ∈ (Submodule.span k (Set.range F.y)).map J.r2 := by
    rw [Submodule.map_span,← Set.range_comp,show J.r2 ∘ F.y =
      Sym.sq (MvPolynomial.X : Vec (PlaneRing k)) from funext F.read_y,sq_basis]
    exact J.quad hx
  obtain ⟨y,hy,e⟩ := q
  obtain ⟨a,b,h⟩ := P.decompose (J.U.sub_mem hx (inc hy)) (by rw [map_sub,e,sub_self])
  exact Submodule.mem_sup.mpr ⟨y,hy,x-y,Submodule.mem_span_pair.mpr ⟨a,b,h⟩,by abel⟩

end Frame
end FanoThreefolds.PanelE.GenusTenRecognition
