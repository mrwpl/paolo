import FanoThreefolds.PanelGIndexBoundVanishing

open CategoryTheory AlgebraicGeometry
open Stacks.Ample (tensorPowModule)

universe u
namespace FanoThreefolds.PanelG

/-- If `r > 4`, the first four negative integral exponents give distinct roots
of a polynomial of degree at most three whose value at zero is one. -/
private theorem le_four_of_euler_roots (r : ℤ) (p : Polynomial ℚ)
    (deg : p.natDegree ≤ 3) (atZero : p.eval 0 = 1)
    (roots : ∀ j : ℤ, 0 < j → j < r → p.eval ((-j : ℤ) : ℚ) = 0) : r ≤ 4 := by
  by_contra hr
  let f (i : Fin 4) : ℚ := ((-((i.val : ℤ) + 1) : ℤ) : ℚ)
  have inj : Function.Injective f := by
    intro i j h
    have eq : -((i.val : ℤ) + 1) = -((j.val : ℤ) + 1) := Int.cast_injective (α := ℚ) h
    apply Fin.ext
    omega
  have eval (i : Fin 4) : p.eval (f i) = 0 := roots ((i.val : ℤ) + 1) (by omega) (by omega)
  have hp := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p inj eval
    (by simpa using Nat.lt_succ_of_le deg)
  simp [hp] at atZero

theorem primitiveFanoIndexBound_proved : PrimitiveFanoIndexBoundStatement.{u} := by
  intro k _ _ _ X s _ _ hd H _ hH _ _ _ ample _ r hr root
  let P := tensorPowModule X H
  letI (n : ℤ) : (P n).IsCoherent := SheafOfModules.isCoherent_of_isInvertible k s (P n)
  obtain ⟨one, vanishes⟩ := eulerValuesOfAnticanonicalRoot s hd H hH ample r hr root
  obtain ⟨p, deg, values, _⟩ := tensorEulerPolynomialWithDegree s 3 hd H
  have eval (n : ℤ) : p.eval (n : ℚ) = (eulerCharacteristic k s (P n) : ℚ) := by
    let N := Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 H n
    let e : N ≅ P n := Stacks.PowerFamilyBridge.tensorPowerModuleIso X H n
    exact (values n).trans (congrArg (fun z : ℤ => (z : ℚ))
      (@eulerCharacteristic_eq_of_iso k _ X s _ N (P n)
        (SheafOfModules.isCoherent_of_isInvertible k s N) _ e))
  refine ⟨by omega, le_four_of_euler_roots r p (Polynomial.natDegree_le_iff_degree_le.mpr deg) ?_ ?_⟩
  · simpa only [Int.cast_zero, one, Int.cast_one, P] using eval 0
  · intro j hj hjr
    simpa only [P, vanishes j hj hjr, Int.cast_zero] using eval (-j)

end FanoThreefolds.PanelG
