import FanoThreefolds.NativeGenusSevenConstructionChartPresentation
import FanoThreefolds.NativeGenusSevenConstructionPentagonAlgebra

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u v
namespace FanoThreefolds.PanelE.GenusSeven.Pentagon
open Spinor
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

variable {R : Type*} [CommRing R]

def edges (z : Fin 16 → R) : Fin 5 → R := ![z 1, z 5, z 8, z 10, -z 4]

def matrixEntries (t : Fin 5 → R) : Fin 10 → R :=
  ![t 0,0,0,-t 4,t 1,0,0,t 2,0,t 3]

def rowValue (z : Fin 16 → R) : Fin 10 → R :=
  ![z 2,z 3,z 6,z 7,z 9,z 11 - z 1,z 12 - z 5,z 13 - z 8,z 14 - z 10,z 15 + z 4]

def pentagonVector (s : R) (t : Fin 5 → R) : Fin 16 → R := vector s (matrixEntries t) t

theorem edges_vector (s : R) (t : Fin 5 → R) : edges (pentagonVector s t) = t := by
  funext i
  fin_cases i <;> simp [edges, pentagonVector, vector, matrixEntries]

theorem rows_vector (s : R) (t : Fin 5 → R) : rowValue (pentagonVector s t) = 0 := by
  funext i
  fin_cases i <;> simp [rowValue, pentagonVector, vector, matrixEntries]

theorem recover_vector (z : Fin 16 → R) (hr : rowValue z = 0) :
    pentagonVector (z 0) (edges z) = z := by
  have e2 : z 2 = 0 := congrFun hr 0
  have e3 : z 3 = 0 := congrFun hr 1
  have e6 : z 6 = 0 := congrFun hr 2
  have e7 : z 7 = 0 := congrFun hr 3
  have e9 : z 9 = 0 := congrFun hr 4
  have y0 : z 11 = z 1 := sub_eq_zero.mp (congrFun hr 5)
  have y1 : z 12 = z 5 := sub_eq_zero.mp (congrFun hr 6)
  have y2 : z 13 = z 8 := sub_eq_zero.mp (congrFun hr 7)
  have y3 : z 14 = z 10 := sub_eq_zero.mp (congrFun hr 8)
  have tail : z 15 + z 4 = 0 := congrFun hr 9
  have y4 : z 15 = -z 4 := calc
    z 15 = (z 15 + z 4) - z 4 := by ring
    _ = -z 4 := by rw [tail, zero_sub]
  funext i
  fin_cases i <;> simp [pentagonVector, vector, matrixEntries, edges, e2, e3, e6, e7, e9, y0, y1, y2, y3, y4]

theorem cartan_vector_top (s : R) (t : Fin 5 → R) (i : Fin 5) :
    cartanValue (pentagonVector s t) (Fin.castAdd 5 i) = residual s t i := by
  fin_cases i <;> simp [cartanValue, pentagonVector, matrixEntries, vector, residual] <;> ring

theorem cartan_vector_bottom (s : R) (t : Fin 5 → R) (i : Fin 5) :
    cartanValue (pentagonVector s t) (Fin.natAdd 5 i) = kernelResidual t i := by
  fin_cases i <;> simp [cartanValue, pentagonVector, matrixEntries, vector, kernelResidual] <;> ring

theorem vector_valid (t : Fin 5 → R) (h : ∀ i, residual 1 t i = 0) :
    cartanValue (pentagonVector 1 t) = 0 := by
  have e : t = PanelB.Plucker.signedFive (matrixEntries t) := by
    funext i
    apply sub_eq_zero.mp
    calc
      t i - PanelB.Plucker.signedFive (matrixEntries t) i =
          cartanValue (pentagonVector 1 t) (Fin.castAdd 5 i) := by
            simpa only [pentagonVector, one_mul] using (cartanValue_top 1 (matrixEntries t) t i).symm
      _ = 0 := (cartan_vector_top 1 t i).trans (h i)
  have ident : pentagonVector 1 t = graphVector (matrixEntries t) :=
    congrArg (vector 1 (matrixEntries t)) e
  rw [ident]
  exact funext (graphVector_vanishes _)

theorem no_zero_scalar [IsDomain R] (z : Fin 16 → R) (hz : cartanValue z = 0)
    (hr : rowValue z = 0) (h0 : z 0 = 0) : z = 0 := by
  let t := edges z
  have e : pentagonVector 0 t = z := by simpa only [h0] using recover_vector z hr
  have a (i : Fin 5) : residual 0 t i = 0 :=
    (cartan_vector_top 0 t i).symm.trans ((congrArg (fun b => cartanValue b (Fin.castAdd 5 i)) e).trans
      (congrFun hz _))
  have b (i : Fin 5) : kernelResidual t i = 0 :=
    (cartan_vector_bottom 0 t i).symm.trans ((congrArg (fun b => cartanValue b (Fin.natAdd 5 i)) e).trans
      (congrFun hz _))
  have ht := no_infinity t a b
  rw [← e, ht]
  funext i
  fin_cases i <;> simp [pentagonVector, vector, matrixEntries]

def coordinateLinear (k : Type u) [Field k] (i : Fin 16) : polyGrading k 15 1 :=
  ⟨X i, isHomogeneous_X k i⟩

def rows (k : Type u) [Field k] : Fin 10 → polyGrading k 15 1 :=
  let x := coordinateLinear k
  ![x 2,x 3,x 6,x 7,x 9,x 11 - x 1,x 12 - x 5,x 13 - x 8,x 14 - x 10,x 15 + x 4]

theorem eval_rows {k : Type u} [Field k] (φ : MvPolynomial (Fin 16) k →+* R) (i : Fin 10) :
    φ (rows k i).val = rowValue (φ ∘ X) i := by
  fin_cases i <;> simp [rows, coordinateLinear, rowValue]

def familyDegree : Fin 10 ⊕ Fin 10 → ℕ := Sum.elim (fun _ => 2) (fun _ => 1)
def family (k : Type u) [Field k] : (i : Fin 10 ⊕ Fin 10) → polyGrading k 15 (familyDegree i)
  | .inl i => cartanQuadrics k i
  | .inr i => rows k i

def testIdeal (k : Type u) [Field k] :
    (AlgebraicGeometry.Proj (polyGrading k 15)).IdealSheafData :=
  ⨆ i, PanelG.RegularCut.equationIdeal (family k i)

theorem testIdeal_eq (k : Type u) [Field k] :
    testIdeal k = spinorIdeal k ⊔ ⨆ i, PanelG.RegularCut.equationIdeal (rows k i) := by
  unfold testIdeal spinorIdeal
  exact iSup_sum

end
end FanoThreefolds.PanelE.GenusSeven.Pentagon
