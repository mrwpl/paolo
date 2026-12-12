import FanoThreefolds.NativeGenusSevenConstructionPureScalarKernel

open Matrix
open scoped Matrix
namespace FanoThreefolds.PanelE.GenusSeven.Orthogonal
open Spinor
variable {R : Type*} [CommRing R]

/-- Over every coefficient ring the spinors annihilated by a normalized maximal
isotropic graph form its single free pure-spinor line. This checks the converse
incidence even when test rings have nilpotents. -/
theorem pure_spinor_line (j : Fin 16) (a : Fin 10 → R) (z : Fin 16 → R) :
    (∀ r, clifford (graph (evenMask j) a r) z = 0) ↔ z = fun i => z j * chartVector j a i := by
  let w := fun i => z j * chartVector j a i
  have acts (r : Fin 5) : clifford (graph (evenMask j) a r) (chartVector j a) = 0 :=
    (graph_annihilator j (graph (evenMask j) a r) a).2
      ⟨Pi.single r 1,Matrix.single_one_vecMul r (graph (evenMask j) a)⟩
  have annihilates (r : Fin 5) : clifford (graph (evenMask j) a r) w = 0 := by
    change clifford (graph (evenMask j) a r) (fun i => z j * chartVector j a i) = 0
    rw [clifford_mul,acts r]
    funext i
    exact mul_zero _
  constructor
  · intro hz
    have same : w j = z j := (congrArg (z j * ·) (chartVector_pivot j a)).trans (mul_one _)
    exact pure_kernel_ext_pivot j a z w hz annihilates same.symm
  · intro hz r
    exact (congrArg (clifford (graph (evenMask j) a r)) hz).trans (annihilates r)

/-- Equality of normalized native Grassmannian charts forces the original
half-spin coordinates to agree projectively, by a unit of the test ring. -/
theorem spinors_proportional_of_row_equivalence (j l : Fin 16) (a b : Fin 10 → R)
    (E : Matrix (Fin 5) (Fin 5) R)
    (eqn : graph (evenMask j) a = E * graph (evenMask l) b) :
    ∃ c : Rˣ, chartVector l b = fun i => (c:R) * chartVector j a i := by
  have h := (pure_spinor_line j a (chartVector l b)).1 (fun r => by
    apply (graph_annihilator l _ b).2
    exact ⟨E r,(congrFun eqn r).symm⟩)
  let u := chartVector l b j
  let v := chartVector j a l
  have huv : u*v=1 := (congrFun h l).symm.trans (chartVector_pivot l b)
  let c : IsUnit u := isUnit_iff_exists_inv.mpr ⟨v,huv⟩
  exact ⟨c.unit,h.trans (congrArg (fun x : R => fun i => x * chartVector j a i) c.unit_spec.symm)⟩

end FanoThreefolds.PanelE.GenusSeven.Orthogonal
