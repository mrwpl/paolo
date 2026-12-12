import FanoThreefolds.NativeGenusSevenConstructionPureDegreeOne
import FanoThreefolds.NativeGenusSevenConstructionPureFourSlots

namespace FanoThreefolds.PanelE.GenusSeven.Orthogonal
open Spinor
variable {R : Type*} [CommRing R]

/-- The scalar coordinate detects equality in the kernel of the scalar-chart
Clifford equations, including over rings with zero-divisors. -/
theorem scalar_pure_kernel_ext (a : Fin 10 → R) (z w : Fin 16 → R)
    (hz : ∀ r, clifford (graph (evenMask 0) a r) z = 0)
    (hw : ∀ r, clifford (graph (evenMask 0) a r) w = 0) (h0 : z 0 = w 0) : z = w := by
  have two : alternatingPart z = alternatingPart w :=
    (scalar_pure_twoForm a z hz).trans
      ((congrArg (fun c : R => fun i => c * a i) h0).trans (scalar_pure_twoForm a w hw).symm)
  let s := z 0
  let b := alternatingPart z
  have zparts : vector s b (lastPart z) = z := vector_parts z
  have wparts : vector s b (lastPart w) = w :=
    (congrArg₂ (fun c : R => fun m : Fin 10 → R => vector c m (lastPart w)) h0 two).trans (vector_parts w)
  have four : lastPart z = lastPart w := by
    apply scalar_fourForm_ext a s b
    intro r
    exact (congrArg (clifford (graph (evenMask 0) a r)) zparts).trans
      ((hz r).trans ((hw r).symm.trans (congrArg (clifford (graph (evenMask 0) a r)) wparts).symm))
  exact zparts.symm.trans ((congrArg (vector s b) four).trans wparts)

private theorem frame_graph_row (j : Fin 16) (a : Fin 10 → R) (r : Fin 5) :
    vectorInFrame j (graph (evenMask j) a r) = graph (evenMask 0) a r := by
  exact (congrArg₂ (fun x y : Fin 5 → R => Fin.append x y)
    (funext (graph_chosen (evenMask j) a r))
    (funext (graph_other (evenMask j) a r))).trans (scalar_graph_row a r).symm

/-- The same comparison on every even chart, using the original pivot
and hyperbolic basis. -/
theorem pure_kernel_ext_pivot (j : Fin 16) (a : Fin 10 → R) (z w : Fin 16 → R)
    (hz : ∀ r, clifford (graph (evenMask j) a r) z = 0)
    (hw : ∀ r, clifford (graph (evenMask j) a r) w = 0) (pivot_eq : z j = w j) : z = w := by
  have transfer (v : Fin 16 → R) (hv : ∀ r, clifford (graph (evenMask j) a r) v = 0)
      (r : Fin 5) : clifford (graph (evenMask 0) a r) (frame j v) = 0 := by
    rw [←frame_graph_row j a r]
    exact (clifford_frame_iff j (graph (evenMask j) a r) v).2 (hv r)
  exact (frame j).injective (scalar_pure_kernel_ext a (frame j z) (frame j w)
    (transfer z hz) (transfer w hw) ((frame_scalar j z).trans (pivot_eq.trans (frame_scalar j w).symm)))

end FanoThreefolds.PanelE.GenusSeven.Orthogonal
