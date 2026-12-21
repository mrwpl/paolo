import FanoThreefolds.NativeGenusTenRecognitionAuxiliary
import FanoThreefolds.NativeGenusTenConstructionGraph

/-! The fourteen recovered sections satisfy every equation in the fixed
split adjoint model. The two rows below use the pivot in columns 2 and 4. -/

universe u v
namespace FanoThreefolds.PanelE.GenusTenRecognition
open GenusTen GenusTen.Adjoint

variable {R : Type v} [CommRing R]

set_option maxHeartbeats 880000 in
private theorem pivot_rows (a b c d e f i j A B C h r x : R)
    (cw : r*C = a*c-b*b) (dw : r*(h+A) = a*d-b*c) (bw : r*B = b*d-c*c)
    (first : a*B-b*(h+A)+c*C = 0) (second : b*B-c*(h+A)+d*C = 0)
    (row0 : r*e = A*a-C*b) (row1 : r*f = A*b-C*c) (row2 : r*i = A*c-C*d)
    (row3 : r*j = A*d-((h+A)*d-B*c)) (corner : r*x = h*A-B*C) :
    ∀ l m : Fin 7,
      r * adjointPlucker ![x,j,r,-d,a,e,-b,f,B,-i,-c,C,h,A] l m =
      minors ![c,-B,0,-b,r,A,-d] ![b,-h,-r,-a,0,C,-c] l m := by
  intro l m
  fin_cases l <;> fin_cases m
  · change r * (0) = (c) * (b) - (b) * (c)
    ring
  · change r * (-(-i)) = (c) * (-h) - (b) * (-B)
    linear_combination row2 - second
  · change r * (-c) = (c) * (-r) - (b) * (0)
    ring
  · change r * (-(C)) = (c) * (-a) - (b) * (-b)
    linear_combination -cw
  · change r * (-b) = (c) * (0) - (b) * (r)
    ring
  · change r * (-(f)) = (c) * (C) - (b) * (A)
    linear_combination -row1
  · change r * (B) = (c) * (-c) - (b) * (-d)
    linear_combination bw
  · change r * (-i) = (-B) * (b) - (-h) * (c)
    linear_combination -(row2 - second)
  · change r * (0) = (-B) * (-h) - (-h) * (-B)
    ring
  · change r * (B) = (-B) * (-r) - (-h) * (0)
    ring
  · change r * (f) = (-B) * (-a) - (-h) * (-b)
    linear_combination row1 - first
  · change r * (h) = (-B) * (0) - (-h) * (r)
    ring
  · change r * (x) = (-B) * (C) - (-h) * (A)
    linear_combination corner
  · change r * (j) = (-B) * (-c) - (-h) * (-d)
    linear_combination row3
  · change r * (-(-c)) = (0) * (b) - (-r) * (c)
    ring
  · change r * (-(B)) = (0) * (-h) - (-r) * (-B)
    ring
  · change r * (0) = (0) * (-r) - (-r) * (0)
    ring
  · change r * (-b) = (0) * (-a) - (-r) * (-b)
    ring
  · change r * (r) = (0) * (0) - (-r) * (r)
    ring
  · change r * (A) = (0) * (C) - (-r) * (A)
    ring
  · change r * (-d) = (0) * (-c) - (-r) * (-d)
    ring
  · change r * (C) = (-b) * (b) - (-a) * (c)
    linear_combination -(-cw)
  · change r * (-(f)) = (-b) * (-h) - (-a) * (-B)
    linear_combination -(row1 - first)
  · change r * (-(-b)) = (-b) * (-r) - (-a) * (0)
    ring
  · change r * (0) = (-b) * (-a) - (-a) * (-b)
    ring
  · change r * (a) = (-b) * (0) - (-a) * (r)
    ring
  · change r * (e) = (-b) * (C) - (-a) * (A)
    linear_combination row0
  · change r * (-(h+A)) = (-b) * (-c) - (-a) * (-d)
    linear_combination -dw
  · change r * (-(-b)) = (r) * (b) - (0) * (c)
    ring
  · change r * (-(h)) = (r) * (-h) - (0) * (-B)
    ring
  · change r * (-(r)) = (r) * (-r) - (0) * (0)
    ring
  · change r * (-(a)) = (r) * (-a) - (0) * (-b)
    ring
  · change r * (0) = (r) * (0) - (0) * (r)
    ring
  · change r * (C) = (r) * (C) - (0) * (A)
    ring
  · change r * (-c) = (r) * (-c) - (0) * (-d)
    ring
  · change r * (f) = (A) * (b) - (C) * (c)
    linear_combination -(-row1)
  · change r * (-(x)) = (A) * (-h) - (C) * (-B)
    linear_combination -(corner)
  · change r * (-(A)) = (A) * (-r) - (C) * (0)
    ring
  · change r * (-(e)) = (A) * (-a) - (C) * (-b)
    linear_combination -(row0)
  · change r * (-(C)) = (A) * (0) - (C) * (r)
    ring
  · change r * (0) = (A) * (C) - (C) * (A)
    ring
  · change r * (-i) = (A) * (-c) - (C) * (-d)
    linear_combination -row2
  · change r * (-(B)) = (-d) * (b) - (-c) * (c)
    linear_combination -(bw)
  · change r * (-(j)) = (-d) * (-h) - (-c) * (-B)
    linear_combination -(row3)
  · change r * (-(-d)) = (-d) * (-r) - (-c) * (0)
    ring
  · change r * (h+A) = (-d) * (-a) - (-c) * (-b)
    linear_combination -(-dw)
  · change r * (-(-c)) = (-d) * (0) - (-c) * (r)
    ring
  · change r * (-(-i)) = (-d) * (C) - (-c) * (A)
    linear_combination -(-row2)
  · change r * (0) = (-d) * (-c) - (-c) * (-d)
    ring

private theorem pf_pivot [IsDomain R] {r : R} (hr : r ≠ 0) (x : Fin 14 → R)
    (u v : Fin 7 → R) (h : ∀ l m, r * adjointPlucker x l m = minors u v l m)
    (q : Fin 35) : values x q = 0 := by
  let p := adjointPlucker x
  have pair (i j k l) : r^2 * (p i j * p k l) = minors u v i j * minors u v k l := by
    rw [← h,← h]
    unfold p
    ring
  have rel (a b c d) :
      r^2 * (p a b * p c d - p a c * p b d + p a d * p b c) =
      minors u v a b * minors u v c d - minors u v a c * minors u v b d +
        minors u v a d * minors u v b c := by
    rw [mul_add,mul_sub,pair,pair,pair]
  apply mul_left_cancel₀ (pow_ne_zero 2 hr)
  rw [mul_zero,← minors_vanish u v q]
  fin_cases q
  · exact rel 0 1 2 3
  · exact rel 0 1 2 4
  · exact rel 0 1 2 5
  · exact rel 0 1 2 6
  · exact rel 0 1 3 4
  · exact rel 0 1 3 5
  · exact rel 0 1 3 6
  · exact rel 0 1 4 5
  · exact rel 0 1 4 6
  · exact rel 0 1 5 6
  · exact rel 0 2 3 4
  · exact rel 0 2 3 5
  · exact rel 0 2 3 6
  · exact rel 0 2 4 5
  · exact rel 0 2 4 6
  · exact rel 0 2 5 6
  · exact rel 0 3 4 5
  · exact rel 0 3 4 6
  · exact rel 0 3 5 6
  · exact rel 0 4 5 6
  · exact rel 1 2 3 4
  · exact rel 1 2 3 5
  · exact rel 1 2 3 6
  · exact rel 1 2 4 5
  · exact rel 1 2 4 6
  · exact rel 1 2 5 6
  · exact rel 1 3 4 5
  · exact rel 1 3 4 6
  · exact rel 1 3 5 6
  · exact rel 1 4 5 6
  · exact rel 2 3 4 5
  · exact rel 2 3 4 6
  · exact rel 2 3 5 6
  · exact rel 2 4 5 6
  · exact rel 3 4 5 6

namespace Recovery

variable {k : Type u} [Field k] [Algebra k R]
  {V : Submodule k R} {J : Jets V} {P : Pencil J} {H : Hankel P}
  (D : Recovery H)

def tuple : Fin 14 → R :=
  ![D.x,D.q 3,H.B.r,-H.p 3,H.p 0,D.q 0,-H.p 1,D.q 1,H.w 2,-D.q 2,-H.p 2,
    H.w 0,H.w 1-D.A,D.A]

theorem tuple_mem (l : Fin 14) : D.tuple l ∈ V := by
  fin_cases l
  · exact D.xm
  · exact D.qm 3
  · exact J.UV H.B.rm
  · exact V.neg_mem (J.UV (H.pU 3))
  · exact J.UV (H.pU 0)
  · exact D.qm 0
  · exact V.neg_mem (J.UV (H.pU 1))
  · exact D.qm 1
  · exact J.UV (H.wU 2)
  · exact V.neg_mem (D.qm 2)
  · exact V.neg_mem (J.UV (H.pU 2))
  · exact J.UV (H.wU 0)
  · exact V.sub_mem (J.UV (H.wU 1)) D.am
  exact D.am

theorem vanish [IsDomain R] (l : Fin 35) : values D.tuple l = 0 := by
  let h := H.w 1 - D.A
  have eq : h + D.A = H.w 1 := sub_add_cancel _ _
  have m := pivot_rows (H.p 0) (H.p 1) (H.p 2) (H.p 3)
    (D.q 0) (D.q 1) (D.q 2) (D.q 3) D.A (H.w 2) (H.w 0) h H.B.r D.x
    H.cw (by rw [eq]; exact H.dw) H.bw (by rw [eq]; exact H.minors.first)
    (by rw [eq]; exact H.minors.second)
    (D.row 0) (D.row 1) (D.row 2) (by rw [eq]; exact D.row 3) D.corner
  exact pf_pivot H.B.rn D.tuple _ _ m l

end Recovery
end FanoThreefolds.PanelE.GenusTenRecognition
