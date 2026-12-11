import FanoThreefolds.NativeGenusNineConstructionTestSlice
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

universe u
namespace FanoThreefolds.PanelE.GenusNine.TestSlice

variable {R : Type u} [CommRing R]

def symmetricDet (v : Fin 6 → R) : R :=
  v 0*v 3*v 5 + 2*v 1*v 2*v 4 - v 0*v 4^2 - v 3*v 2^2 - v 5*v 1^2

def bigCuts (v : Fin 6 → R) : Fin 6 → R :=
  ![v 0-symmetricDet v, v 3-symmetricDet v, v 5-symmetricDet v,
    v 3*v 5-v 4^2+1, v 0*v 5-v 2^2+1, v 0*v 3-v 1^2+1]

def chartEntries (r : ChartPoint R) : Fin 6 → R := ![r.y,r.a,r.b,r.y,r.c,r.y]

theorem det_entries (r : ChartPoint R) : symmetricDet (chartEntries r) = r.y := by
  change r.y*r.y*r.y+2*r.a*r.b*r.c-r.y*r.c^2-r.y*r.b^2-r.y*r.a^2 = r.y
  rw [r.ha,r.hb,r.hc]
  linear_combination 2 * r.hprod

theorem entries_cut (r : ChartPoint R) : ∀ i, bigCuts (chartEntries r) i = 0 := by
  intro i
  fin_cases i
  · exact sub_eq_zero.mpr (det_entries r).symm
  · exact sub_eq_zero.mpr (det_entries r).symm
  · exact sub_eq_zero.mpr (det_entries r).symm
  · change r.y*r.y-r.c^2+1=0
    linear_combination -r.hc
  · change r.y*r.y-r.b^2+1=0
    linear_combination -r.hb
  · change r.y*r.y-r.a^2+1=0
    linear_combination -r.ha

def fromCuts (half : R) (hhalf : half*2=1) (v : Fin 6 → R) (hv : ∀ i, bigCuts v i = 0) :
    ChartPoint R := by
  have td : v 0 = symmetricDet v := sub_eq_zero.mp (hv 0)
  have s3 : v 3 = v 0 := (sub_eq_zero.mp (hv 1)).trans td.symm
  have s5 : v 5 = v 0 := (sub_eq_zero.mp (hv 2)).trans td.symm
  have aa : v 1^2 = v 0^2+1 := by
    have h : v 0*v 3-v 1^2+1=0 := hv 5
    rw [s3] at h
    linear_combination -h
  have bb : v 2^2 = v 0^2+1 := by
    have h : v 0*v 5-v 2^2+1=0 := hv 4
    rw [s5] at h
    linear_combination -h
  have cc : v 4^2 = v 0^2+1 := by
    have h : v 3*v 5-v 4^2+1=0 := hv 3
    rw [s3,s5] at h
    linear_combination -h
  refine ⟨v 0,v 1,v 2,v 4,aa,bb,cc,?_⟩
  unfold symmetricDet at td
  rw [s3,s5,aa,bb,cc] at td
  have twice : 2*(v 1*v 2*v 4-v 0*(v 0^2+2))=0 := by linear_combination -td
  apply sub_eq_zero.mp
  calc
    _ = (half*2)*(v 1*v 2*v 4-v 0*(v 0^2+2)) := by rw [hhalf,one_mul]
    _ = 0 := by rw [mul_assoc,twice,mul_zero]

theorem entries_fromCuts (half : R) (hhalf : half*2=1) (v : Fin 6 → R) (hv : ∀ i, bigCuts v i = 0) :
    chartEntries (fromCuts half hhalf v hv) = v := by
  have h0 : v 0 = symmetricDet v := sub_eq_zero.mp (hv 0)
  have h3 : v 3 = symmetricDet v := sub_eq_zero.mp (hv 1)
  have h5 : v 5 = symmetricDet v := sub_eq_zero.mp (hv 2)
  funext i
  fin_cases i <;> first | rfl | exact h0.trans h3.symm | exact h0.trans h5.symm

/-- This elimination works on arbitrary coefficient algebras of the original
field, so the resulting presentation also controls nilpotents. -/
def chartPresentationEquiv (half : R) (hhalf : half*2=1) :
    {v : Fin 6 → R // ∀ i, bigCuts v i = 0} ≃ ChartPoint R where
  toFun v := fromCuts half hhalf v.val v.property
  invFun p := ⟨chartEntries p,entries_cut p⟩
  left_inv v := Subtype.ext (entries_fromCuts half hhalf v.val v.property)
  right_inv p := by cases p; rfl

end FanoThreefolds.PanelE.GenusNine.TestSlice
