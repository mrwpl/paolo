import FanoThreefolds.NativeGenusEightRecognitionRowLift
import FanoThreefolds.NativeGenusEightRecognitionIndependentValues

open Matrix

universe u v w z w' v'
namespace FanoThreefolds.PanelE.GenusEightRecognition.Pfaffian

open API20261208.GenusEight

variable {A : Type*} [CommRing A] [IsDomain A]

/-- Two corrected rows and one regular pivot suffice for all fifteen
Plücker equations. No division is made in the homogeneous coordinate ring. -/
theorem plucker_values (x : A) (r s : Fin 4 → A) (y : Fin 6 → A)
    (nz : y 0 ≠ 0) (p : pf y = 0)
    (hr : front y r = 0) (hs : front y s = 0)
    (h : x * y 0 - r 0 * s 1 + r 1 * s 0 = 0) :
    ∀ i, TestSlice.quadValues (pack x r s y) i = 0 := by
  have a : r 0 * y 3 - r 1 * y 1 + r 2 * y 0 = 0 := congrFun hr 0
  have b : s 0 * y 3 - s 1 * y 1 + s 2 * y 0 = 0 := congrFun hs 0
  have c : r 0 * y 4 - r 1 * y 2 + r 3 * y 0 = 0 := congrFun hr 1
  have d : s 0 * y 4 - s 1 * y 2 + s 3 * y 0 = 0 := congrFun hs 1
  have e1 : x * y 1 - r 0 * s 2 + r 2 * s 0 = 0 := by
    apply mul_left_cancel₀ nz
    linear_combination y 1 * h - r 0 * b + s 0 * a
  have e2 : x * y 2 - r 0 * s 3 + r 3 * s 0 = 0 := by
    apply mul_left_cancel₀ nz
    linear_combination y 2 * h - r 0 * d + s 0 * c
  have e3 : x * y 3 - r 1 * s 2 + r 2 * s 1 = 0 := by
    apply mul_left_cancel₀ nz
    linear_combination y 3 * h - r 1 * b + s 1 * a
  have e4 : x * y 4 - r 1 * s 3 + r 3 * s 1 = 0 := by
    apply mul_left_cancel₀ nz
    linear_combination y 4 * h - r 1 * d + s 1 * c
  have e5 : x * y 5 - r 2 * s 3 + r 3 * s 2 = 0 := by
    apply mul_left_cancel₀ nz
    unfold pf at p
    linear_combination x * p + y 4 * e1 - y 2 * e3 - r 2 * d + s 2 * c
  intro i
  fin_cases i
  · exact h
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  · exact a
  · exact c
  · exact congrFun hr 2
  · exact congrFun hr 3
  · exact b
  · exact d
  · exact congrFun hs 2
  · exact congrFun hs 3
  · exact p

end FanoThreefolds.PanelE.GenusEightRecognition.Pfaffian
