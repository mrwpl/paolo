import FanoThreefolds.NativeGenusSevenConstructionModel
import FanoThreefolds.PanelBRecognitionAlgebra

open MvPolynomial Matrix
universe u v
namespace FanoThreefolds.PanelE.GenusSeven.Spinor

variable {R : Type v} [CommRing R]

/-- The scalar, the two-form and the signed four-form in the frozen model. -/
def vector (s : R) (a : Fin 10 → R) (y : Fin 5 → R) : Fin 16 → R :=
  ![s,a 0,a 1,a 2,a 3,a 4,a 5,a 6,a 7,a 8,a 9,y 0,y 1,y 2,y 3,y 4]

def alternatingPart (z : Fin 16 → R) : Fin 10 → R :=
  ![z 1,z 2,z 3,z 4,z 5,z 6,z 7,z 8,z 9,z 10]

def lastPart (z : Fin 16 → R) : Fin 5 → R := ![z 11,z 12,z 13,z 14,z 15]

theorem vector_parts (z : Fin 16 → R) : vector (z 0) (alternatingPart z) (lastPart z) = z := by
  funext i
  fin_cases i <;> rfl

theorem alternatingPart_vector (s : R) (a : Fin 10 → R) (y : Fin 5 → R) :
    alternatingPart (vector s a y) = a := by funext i; fin_cases i <;> rfl

/-- The literal ten Cartan polynomial values; works for points over any test algebra. -/
def cartanValue (z : Fin 16 → R) : Fin 10 → R :=
  ![z 0 * z 11 - (z 5 * z 10 - z 6 * z 9 + z 7 * z 8),
    z 0 * z 12 + (z 2 * z 10 - z 3 * z 9 + z 4 * z 8),
    z 0 * z 13 - (z 1 * z 10 - z 3 * z 7 + z 4 * z 6),
    z 0 * z 14 + (z 1 * z 9 - z 2 * z 7 + z 4 * z 5),
    z 0 * z 15 - (z 1 * z 8 - z 2 * z 6 + z 3 * z 5),
    z 1 * z 12 + z 2 * z 13 + z 3 * z 14 + z 4 * z 15,
    -(z 1 * z 11) + z 5 * z 13 + z 6 * z 14 + z 7 * z 15,
    -(z 2 * z 11) - z 5 * z 12 + z 8 * z 14 + z 9 * z 15,
    -(z 3 * z 11) - z 6 * z 12 - z 8 * z 13 + z 10 * z 15,
    -(z 4 * z 11) - z 7 * z 12 - z 9 * z 13 - z 10 * z 14]

theorem eval_cartanQuadrics {k : Type u} [Field k] (κ : k →+* R) (z : Fin 16 → R) (i : Fin 10) :
    eval₂Hom κ z (cartanQuadrics k i).val = cartanValue z i := by
  fin_cases i <;> simp [cartanQuadrics, quadraticMonomial, cartanValue]

theorem cartanValue_map {S : Type*} [CommRing S] (φ : R →+* S) (z : Fin 16 → R) (i : Fin 10) :
    φ (cartanValue z i) = cartanValue (φ ∘ z) i := by
  fin_cases i <;> simp [cartanValue]

theorem cartanValue_top (s : R) (a : Fin 10 → R) (y : Fin 5 → R) (i : Fin 5) :
    cartanValue (vector s a y) (Fin.castAdd 5 i) = s * y i - PanelB.Plucker.signedFive a i := by
  fin_cases i <;> simp [cartanValue, vector, PanelB.Plucker.signedFive, PanelB.Plucker.five] <;> ring

theorem cartanValue_bottom (s : R) (a : Fin 10 → R) (y : Fin 5 → R) (i : Fin 5) :
    cartanValue (vector s a y) (Fin.natAdd 5 i) = (PanelB.Plucker.entries a).mulVec y i := by
  fin_cases i <;> simp [cartanValue, vector, PanelB.Plucker.entries, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ] <;> ring

def graphVector (a : Fin 10 → R) : Fin 16 → R := vector 1 a (PanelB.Plucker.signedFive a)

theorem graphVector_vanishes (a : Fin 10 → R) (i : Fin 10) :
    cartanValue (graphVector a) i = 0 := by
  refine Fin.addCases (m := 5) (n := 5) (fun j => ?_) (fun j => ?_) i
  · simpa only [graphVector, cartanValue_top, one_mul, sub_self]
  · exact (cartanValue_bottom 1 a (PanelB.Plucker.signedFive a) j).trans
      (congrFun (PanelB.Plucker.entries_mulVec_signedFive a) j)

/-- On the chart with scalar one all fifteen coordinates are uniquely the
graph entries and their complementary Pfaffians, over the original test ring. -/
theorem normalized_iff {z : Fin 16 → R} (h0 : z 0 = 1) :
    (∀ i, cartanValue z i = 0) ↔ z = graphVector (alternatingPart z) := by
  constructor
  · intro h
    have hy : lastPart z = PanelB.Plucker.signedFive (alternatingPart z) := by
      funext i
      have eqn := cartanValue_top (z 0) (alternatingPart z) (lastPart z) i
      rw [vector_parts, h, h0, one_mul] at eqn
      exact sub_eq_zero.mp eqn.symm
    calc
      z = vector (z 0) (alternatingPart z) (lastPart z) := (vector_parts z).symm
      _ = graphVector (alternatingPart z) := by unfold graphVector; rw [hy, h0]
  · intro h i
    exact (congrArg (fun w => cartanValue w i) h).trans (graphVector_vanishes _ i)

end FanoThreefolds.PanelE.GenusSeven.Spinor
