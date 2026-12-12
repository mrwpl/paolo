import FanoThreefolds.NativeGenusSevenConstructionAdjacentExchange
import FanoThreefolds.NativeGenusSevenConstructionAffineCharts
import Mathlib.Tactic.Ring

namespace FanoThreefolds.PanelE.GenusSeven.Adjacent
open Spinor
variable {R : Type*} [CommRing R]

private theorem read_one (p : Fin 16 → R) :
    parameters 1 p = ![-p 0,-p 5,-p 6,-p 7,p 2,p 3,p 4,p 15,-p 14,p 13] := rfl

private theorem scale_complementary (u z r a b c d : R) (inv : z * u = 1) :
    z * (u*r - a*b + c*d) = r + z*(c*d - a*b) := by
  calc
    _ = (z*u)*r + z*(c*d - a*b) := by ring
    _ = _ := by rw [inv,one_mul]

private def orientedRead (p : Fin 16 → R) : Fin 10 → R :=
  ![-p 0,p 2,p 3,p 4,p 5,p 6,p 7,p 15,-p 14,p 13]

private theorem orient_read_one (p : Fin 16 → R) :
    orient (parameters 1 p) = orientedRead p := by
  rw [read_one]
  change ![-p 0,p 2,p 3,p 4,-(-p 5),-(-p 6),-(-p 7),p 15,-p 14,p 13] =
    ![-p 0,p 2,p 3,p 4,p 5,p 6,p 7,p 15,-p 14,p 13]
  simp only [neg_neg]

private def scaledRead (x : Fin 10 → R) (z : R) : Fin 10 → R :=
  orientedRead (fun i => z * graphVector x i)

private theorem ten_ext {S : Type*} (a b : Fin 10 → S)
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) (h3 : a 3 = b 3)
    (h4 : a 4 = b 4) (h5 : a 5 = b 5) (h6 : a 6 = b 6) (h7 : a 7 = b 7)
    (h8 : a 8 = b 8) (h9 : a 9 = b 9) : a = b := by
  funext i
  fin_cases i <;> assumption

private theorem entry0 (x : Fin 10 → R) (z : R) :
    scaledRead x z 0 = exchange x z 0 := congrArg Neg.neg (mul_one z)

private def middleIndex : Fin 6 → Fin 10 := ![1,2,3,4,5,6]
private def middleSlot : Fin 6 → Fin 16 := ![2,3,4,5,6,7]

private theorem read_middle (p : Fin 16 → R) (i : Fin 6) :
    orientedRead p (middleIndex i) = p (middleSlot i) := by
  fin_cases i <;> simp [middleIndex,middleSlot,orientedRead]

private theorem vector_middle (s : R) (x : Fin 10 → R) (y : Fin 5 → R) (i : Fin 6) :
    Spinor.vector s x y (middleSlot i) = x (middleIndex i) := by
  fin_cases i <;> simp [middleIndex,middleSlot,Spinor.vector]

private theorem exchange_middle (x : Fin 10 → R) (z : R) (i : Fin 6) :
    exchange x z (middleIndex i) = z * x (middleIndex i) := by
  fin_cases i <;> simp [middleIndex,exchange]

private theorem middle_entry (x : Fin 10 → R) (z : R) (i : Fin 6) (j : Fin 10)
    (which : middleIndex i = j) : scaledRead x z j = exchange x z j := by
  subst j
  have graph : graphVector x (middleSlot i) = x (middleIndex i) :=
    vector_middle 1 x (PanelB.Plucker.signedFive x) i
  calc
    scaledRead x z (middleIndex i) = z * graphVector x (middleSlot i) :=
      read_middle (fun t => z * graphVector x t) i
    _ = z * x (middleIndex i) := congrArg (fun t : R => z * t) graph
    _ = exchange x z (middleIndex i) := (exchange_middle x z i).symm

private theorem entry7 (x : Fin 10 → R) (z : R) (inv : z*x 0=1) :
    scaledRead x z 7 = exchange x z 7 :=
  scale_complementary (x 0) z (x 7) (x 1) (x 5) (x 2) (x 4) inv

private theorem entry8 (x : Fin 10 → R) (z : R) (inv : z*x 0=1) :
    scaledRead x z 8 = exchange x z 8 := by
  change -(z * -(x 0*x 8 - x 1*x 6 + x 3*x 4)) = _
  rw [mul_neg,neg_neg]
  exact scale_complementary (x 0) z (x 8) (x 1) (x 6) (x 3) (x 4) inv

private theorem entry9 (x : Fin 10 → R) (z : R) (inv : z*x 0=1) :
    scaledRead x z 9 = exchange x z 9 :=
  scale_complementary (x 0) z (x 9) (x 2) (x 6) (x 3) (x 5) inv

theorem orient_scaled_graph (x : Fin 10 → R) (z : R) (inv : z*x 0=1) :
    orient (parameters 1 (fun i => z * graphVector x i)) = exchange x z := by
  calc
    _ = scaledRead x z := orient_read_one (fun i => z * graphVector x i)
    _ = exchange x z := ten_ext (scaledRead x z) (exchange x z)
      (entry0 x z) (middle_entry x z 0 1 rfl) (middle_entry x z 1 2 rfl) (middle_entry x z 2 3 rfl)
      (middle_entry x z 3 4 rfl) (middle_entry x z 4 5 rfl) (middle_entry x z 5 6 rfl)
      (entry7 x z inv) (entry8 x z inv) (entry9 x z inv)

end FanoThreefolds.PanelE.GenusSeven.Adjacent
