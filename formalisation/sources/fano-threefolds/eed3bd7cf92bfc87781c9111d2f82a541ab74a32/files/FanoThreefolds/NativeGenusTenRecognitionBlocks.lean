import FanoThreefolds.NativeGenusTenRecognitionFirstRows
import FanoThreefolds.NativeGenusTenRecognitionMove

/-! Translate the lifted symmetric matrix twice. The first five cofactor
equations then have only quadratic errors in the pencil. -/

open Matrix Module MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusTenRecognition
open Sym Rows

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
  {V : Submodule k R} {J : Jets V} {P : Pencil J}

namespace Pencil

theorem st (P : Pencil J) : P.s ∈ J.third := ⟨P.sm,P.sz⟩
theorem tt (P : Pencil J) : P.t ∈ J.third := ⟨P.tm,P.tz⟩

def onPair (P : Pencil J) (b c : Six k) : Six R :=
  fun i => b i • P.s + c i • P.t

theorem onPair_mem (P : Pencil J) (b c : Six k) (i : Fin 6) :
    P.onPair b c i ∈ J.third :=
  J.third.add_mem (J.third.smul_mem _ P.st) (J.third.smul_mem _ P.tt)

end Pencil

namespace Frame

theorem read_square (F : Frame P) : J.r2 ∘ F.y = basisSquare k := funext F.read_y

def translated (F : Frame P) (a b : Four k) : Frame P where
  y := shift b (shift a F.y P.s) P.t
  L := F.L + correction a F.y P.s
  N := F.N + correction b (shift a F.y P.s) P.t
  ym := shift_mem J.U b _ _ (shift_mem J.U a _ _ F.ym P.sm) P.tm
  lm i := J.U.add_mem (F.lm i) (correction_mem J.U a _ _ F.ym P.sm i)
  nm i := J.U.add_mem (F.nm i) (correction_mem J.U b _ _ (shift_mem J.U a _ _ F.ym P.sm) P.tm i)
  read_y i := congrFun ((shift_read J.r2 b _ P.tz).trans
    ((shift_read J.r2 a F.y P.sz).trans F.read_square)) i
  lifted i := by
    have e := congrFun (cof_shift b (shift a F.y P.s) P.t) i
    rw [cof_shift a F.y P.s] at e
    refine e.trans ?_
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,F.lifted]
    ring

private theorem coefficient (x : Six R) (hx : ∀ i, x i ∈ J.U)
    (b : Six k) (hy : Six R) (hm : ∀ i, hy i ∈ J.U)
    (ey : J.r2 ∘ hy = basisSquare k)
    (eq : ∀ i : Fin 6, i ≠ 5 → J.r2 (x i) = normal b (basisSquare k) i)
    (i : Fin 6) (hi : i ≠ 5) : x i - normal b hy i ∈ J.third := by
  refine ⟨J.U.sub_mem (hx i) (normal_mem J.U b hy hm i),LinearMap.mem_ker.mpr ?_⟩
  rw [map_sub,eq i hi,show J.r2 (normal b hy i) = normal b (basisSquare k) i from
    congrFun ((normal_read J.r2 b hy).trans (congrArg (normal b) ey)) i,sub_self]

theorem translation [CharZero k] (F : Frame P)
    (hL : ∀ i : Fin 3, i ≠ 2 → cubicVector (J.r2 ∘ F.L) i = 0)
    (hN : ∀ i : Fin 3, i ≠ 2 → cubicVector (J.r2 ∘ F.N) i = 0) :
    ∃ (G : Frame P) (b c : Six k), ∀ i : Fin 6, i ≠ 5 →
      G.L i - normal b G.y i ∈ J.third ∧ G.N i - normal c G.y i ∈ J.third := by
  obtain ⟨b,m,eb⟩ := classify _ (fun i => J.quad (F.lm i)) hL
  obtain ⟨c,n,ec⟩ := classify _ (fun i => J.quad (F.nm i)) hN
  let G := F.translated m n
  have hm := correction_read J.r2 m F.y P.sz
  have hn := correction_read J.r2 n (shift m F.y P.s) P.tz
  rw [shift_read J.r2 m F.y P.sz,F.read_square] at hn
  rw [F.read_square] at hm
  have lm (i : Fin 6) (hi : i ≠ 5) : J.r2 (G.L i) = normal b (basisSquare k) i := by
    change J.r2 (F.L i + correction m F.y P.s i) = _
    rw [map_add,show J.r2 (correction m F.y P.s i) = correction m (basisSquare k) 0 i
      from congrFun hm i]
    exact eb i hi
  have ln (i : Fin 6) (hi : i ≠ 5) : J.r2 (G.N i) = normal c (basisSquare k) i := by
    change J.r2 (F.N i + correction n (shift m F.y P.s) P.t i) = _
    rw [map_add,show J.r2 (correction n (shift m F.y P.s) P.t i) =
      correction n (basisSquare k) 0 i from congrFun hn i]
    exact ec i hi
  exact ⟨G,b,c,fun i hi =>
    ⟨coefficient G.L G.lm b G.y G.ym G.read_square lm i hi,
     coefficient G.N G.nm c G.y G.ym G.read_square ln i hi⟩⟩

end Frame

def rowsAt (b x : Six R) : Six R :=
  ![b 4 * x 2 + b 5 * x 4,
    -(b 2 * x 2 + b 3 * x 4),
    -(b 4 * x 0) + (b 2 - b 5) * x 1 + b 3 * x 3,
    b 0 * x 2 + b 1 * x 4,
    b 2 * x 0 + (b 3 - b 0) * x 1 - b 1 * x 3,0]

private theorem rowsAt_pair (P : Pencil J) (b c : Six k) (x : Six R) (i : Fin 6) :
    rowsAt (P.onPair b c) x i = P.s * normal b x i + P.t * normal c x i := by
  fin_cases i <;> simp [rowsAt,Pencil.onPair,normal,Algebra.smul_def] <;> ring

structure Blocks (P : Pencil J) where
  F : Frame P
  w : Six R
  wm : ∀ i, w i ∈ J.third
  rem : ∀ i : Fin 6, i ≠ 5 → cof F.y i - rowsAt w F.y i ∈ J.third * J.third

theorem blocks [CharZero k] [IsDomain R] (J : Jets V) (pr : Primitive V) :
    ∃ (K : Jets V) (Q : Pencil K), Nonempty (Blocks Q) := by
  obtain ⟨K,Q,F,hl,hn⟩ := aligned J pr
  obtain ⟨G,b,c,h⟩ := F.translation hl hn
  refine ⟨K,Q,⟨⟨G,Q.onPair b c,Q.onPair_mem b c,?_⟩⟩⟩
  intro i hi
  rw [G.lifted,rowsAt_pair,add_sub_add_comm,← mul_sub,← mul_sub]
  exact Submodule.add_mem _ (Submodule.mul_mem_mul Q.st (h i hi).1)
    (Submodule.mul_mem_mul Q.tt (h i hi).2)

end FanoThreefolds.PanelE.GenusTenRecognition
