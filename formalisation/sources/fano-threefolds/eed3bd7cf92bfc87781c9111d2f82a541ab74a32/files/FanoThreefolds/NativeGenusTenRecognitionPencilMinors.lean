import FanoThreefolds.NativeGenusTenRecognitionPencilDivision

/-! Both syzygies and the three signed minors follow from the pencil
comparison. No common-factor assumption on the quadrics is needed. -/

open Matrix Module MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusTenRecognition
open Sym Rows

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
  {V : Submodule k R} {J : Jets V} {P : Pencil J}

def brackets (x y : Vec R) : Vec R := ![x 1*y 2-x 2*y 1,x 2*y 0-x 0*y 2,x 0*y 1-x 1*y 0]

namespace Blocks

variable (B : Blocks P)

def entries : Vec R := ![B.F.y 0,B.F.y 1,B.F.y 3]
def top : Vec R := ![B.w 4,B.F.y 4-B.w 2+B.w 5,-(B.F.y 2+B.w 3)]
def bottom : Vec R := ![-(B.F.y 4+B.w 2),B.F.y 2-B.w 3+B.w 0,B.w 1]
def r : R := B.F.y 5
def error (i : Fin 3) : R := B.r * B.entries i - brackets B.top B.bottom i

private theorem mixed0 : B.top ⬝ᵥ B.entries ∈ J.third * J.third := by
  have h : B.top ⬝ᵥ B.entries = cof B.F.y 2 - rowsAt B.w B.F.y 2 := by
    simp [top,entries,cof,rowsAt,dotProduct,Fin.sum_univ_succ]; ring
  rw [h]
  exact B.rem 2 (by decide)

private theorem mixed1 : B.bottom ⬝ᵥ B.entries ∈ J.third * J.third := by
  have h : B.bottom ⬝ᵥ B.entries = cof B.F.y 4 - rowsAt B.w B.F.y 4 := by
    simp [bottom,entries,cof,rowsAt,dotProduct,Fin.sum_univ_succ]; ring
  rw [h]
  exact B.rem 4 (by decide)

private theorem bounds (i : Fin 3) : B.error i ∈ J.third * J.third := by
  have h (a b : Fin 6) : B.w a * B.w b ∈ J.third * J.third :=
    Submodule.mul_mem_mul (B.wm a) (B.wm b)
  fin_cases i
  · have e : B.error 0 = (cof B.F.y 3 - rowsAt B.w B.F.y 3) -
        (B.w 3 * B.w 0 - B.w 3 * B.w 3 - B.w 1 * B.w 2 + B.w 1 * B.w 5) := by
      simp [error,entries,r,brackets,top,bottom,cof,rowsAt]; ring
    change B.error 0 ∈ J.third * J.third
    rw [e]
    exact Submodule.sub_mem _ (B.rem 3 (by decide)) (Submodule.add_mem _
      (Submodule.sub_mem _ (Submodule.sub_mem _ (h 3 0) (h 3 3)) (h 1 2)) (h 1 5))
  · have e : B.error 1 = -(cof B.F.y 1 - rowsAt B.w B.F.y 1) -
        (B.w 3 * B.w 2 - B.w 4 * B.w 1) := by
      simp [error,entries,r,brackets,top,bottom,cof,rowsAt]; ring
    change B.error 1 ∈ J.third * J.third
    rw [e]
    exact Submodule.sub_mem _ (Submodule.neg_mem _ (B.rem 1 (by decide)))
      (Submodule.sub_mem _ (h 3 2) (h 4 1))
  have e : B.error 2 = (cof B.F.y 0 - rowsAt B.w B.F.y 0) -
      (B.w 4 * B.w 0 - B.w 4 * B.w 3 - B.w 2 * B.w 2 + B.w 5 * B.w 2) := by
    simp [error,entries,r,brackets,top,bottom,cof,rowsAt]; ring
  change B.error 2 ∈ J.third * J.third
  rw [e]
  exact Submodule.sub_mem _ (B.rem 0 (by decide)) (Submodule.add_mem _
    (Submodule.sub_mem _ (Submodule.sub_mem _ (h 4 0) (h 4 3)) (h 2 2)) (h 5 2))

private theorem first_relation (a b w : Vec R) (r : R) :
    a 0 * (r*w 0 - brackets a b 0) + a 1 * (r*w 1 - brackets a b 1) +
    (-a 2) * (-(r*w 2 - brackets a b 2)) + r * (-(a ⬝ᵥ w)) = 0 := by
  simp [brackets,dotProduct,Fin.sum_univ_succ]
  ring

private theorem second_relation (a b w : Vec R) (r : R) :
    b 2 * (r*w 2 - brackets a b 2) + (-b 0) * (-(r*w 0 - brackets a b 0)) +
    b 1 * (r*w 1 - brackets a b 1) + r * (-(b ⬝ᵥ w)) = 0 := by
  simp [brackets,dotProduct,Fin.sum_univ_succ]
  ring

theorem wU (i : Fin 6) : B.w i ∈ J.U := (B.wm i).1
theorem wzero (i : Fin 6) : J.r2 (B.w i) = 0 := (B.wm i).2
theorem rm : B.r ∈ J.U := B.F.ym 5
theorem r_read : J.r2 B.r = basisSquare k 5 := B.F.read_y 5

theorem top_read : J.r2 ∘ B.top = ![0,basisSquare k 4,-basisSquare k 2] := by
  funext i
  fin_cases i <;> simp [top,B.wzero,B.F.read_y,basisSquare]

theorem bottom_read : J.r2 ∘ B.bottom = ![-basisSquare k 4,basisSquare k 2,0] := by
  funext i
  fin_cases i <;> simp [bottom,B.wzero,B.F.read_y,basisSquare]

theorem top_mem (i : Fin 3) : B.top i ∈ J.U := by
  fin_cases i
  · exact B.wU 4
  · exact J.U.add_mem (J.U.sub_mem (B.F.ym 4) (B.wU 2)) (B.wU 5)
  exact J.U.neg_mem (J.U.add_mem (B.F.ym 2) (B.wU 3))

theorem bottom_mem (i : Fin 3) : B.bottom i ∈ J.U := by
  fin_cases i
  · exact J.U.neg_mem (J.U.add_mem (B.F.ym 4) (B.wU 2))
  · exact J.U.add_mem (J.U.sub_mem (B.F.ym 2) (B.wU 3)) (B.wU 0)
  exact B.wU 1

set_option maxHeartbeats 420000 in
theorem equations [IsDomain R] (pr : Primitive V) :
    (∀ i, B.r * B.entries i = brackets B.top B.bottom i) ∧
      B.top ⬝ᵥ B.entries = 0 ∧ B.bottom ⬝ᵥ B.entries = 0 := by
  have z : J.r2 (-B.top 2) = basisSquare k 2 := by
    rw [map_neg,show J.r2 (B.top 2) = -basisSquare k 2 from congrFun B.top_read 2,neg_neg]
  have y : J.r2 (-B.bottom 0) = basisSquare k 4 := by
    rw [map_neg,show J.r2 (B.bottom 0) = -basisSquare k 4 from congrFun B.bottom_read 0,neg_neg]
  obtain ⟨h1,h2,h⟩ := P.compare pr (show B.top 0 ∈ J.third from B.wm 4)
    (B.top_mem 1) (J.U.neg_mem (B.top_mem 2)) B.rm
    (congrFun B.top_read 1) z B.r_read (B.bounds 0) (B.bounds 1)
    (Submodule.neg_mem _ (B.bounds 2)) (Submodule.neg_mem _ B.mixed0)
    (first_relation B.top B.bottom B.entries B.r)
  obtain ⟨h0,_,g⟩ := P.compare pr (show B.bottom 2 ∈ J.third from B.wm 1)
    (J.U.neg_mem (B.bottom_mem 0)) (B.bottom_mem 1) B.rm
    y (congrFun B.bottom_read 1) B.r_read (B.bounds 2)
    (Submodule.neg_mem _ (B.bounds 0)) (B.bounds 1) (Submodule.neg_mem _ B.mixed1)
    (second_relation B.top B.bottom B.entries B.r)
  refine ⟨fun i => sub_eq_zero.mp ?_,neg_eq_zero.mp h,neg_eq_zero.mp g⟩
  fin_cases i
  · exact neg_eq_zero.mp h0
  · exact h1
  exact neg_eq_zero.mp h2

end Blocks
end FanoThreefolds.PanelE.GenusTenRecognition
