import FanoThreefolds.LowGenusTargets
import FanoThreefolds.PanelEAnticanonicalSectionCurve

open AlgebraicGeometry CategoryTheory
open Stacks.Ample (tensorPowModule)

universe u
namespace FanoThreefolds.PanelE.LowGenus

private theorem polynomial_of_four_euler_values (P : Polynomial ℚ) (bound : P.natDegree ≤ 3)
    (h : ℚ) (z : P.eval 0 = 1) (a : P.eval 1 = h)
    (b : P.eval (-1) = -1) (c : P.eval (-2) = -h) (x : ℚ) :
    12 * P.eval x = (2*h-6)*x*(x+1)*(2*x+1) + 12*(2*x+1) := by
  have ev (t : ℚ) : P.eval t = P.coeff 0 + P.coeff 1 * t +
      P.coeff 2 * t^2 + P.coeff 3 * t^3 := by
    rw [Polynomial.eval_eq_sum_range' (n := 4) (by omega : P.natDegree < 4) t]
    simp [Finset.sum_range_succ]
  have e0 := ev 0
  have e1 := ev 1
  have e2 := ev (-1)
  have e3 := ev (-2)
  rw [z] at e0
  rw [a] at e1
  rw [b] at e2
  rw [c] at e3
  norm_num at e0 e1 e2 e3
  have c0 : P.coeff 0 = 1 := by linarith only [e0]
  have c1 : P.coeff 1 = (h+9)/6 := by linarith only [e0,e1,e2,e3]
  have c2 : P.coeff 2 = (h-3)/2 := by linarith only [e0,e1,e2,e3]
  have c3 : P.coeff 3 = (h-3)/3 := by linarith only [e0,e1,e2,e3]
  rw [ev, c0, c1, c2, c3]
  ring

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3)

/-- Euler polynomial of the actual anticanonical polarization, including negative twists. -/
theorem anticanonicalEuler (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X H) (n : ℤ) :
    12 * linePowerEuler s H n =
      selfIntersectionNumber k s (𝟙 X) 3 dim.le H * n * (n+1) * (2*n+1) + 12*(2*n+1) := by
  let h : ℤ := Module.finrank k (globalSectionsOverField k s H)
  obtain ⟨p,degree,values,_⟩ := tensorEulerPolynomialWithDegree s 3 dim H
  have val (m : ℤ) : p.eval (m : ℚ) = (linePowerEuler s H m : ℚ) := by
    let M := Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 H m
    exact (values m).trans (congrArg (fun t : ℤ => (t : ℚ))
      (@eulerCharacteristic_eq_of_iso k _ X s _ M (tensorPowModule X H m)
        (SheafOfModules.isCoherent_of_isInvertible k s M)
        (SheafOfModules.isCoherent_of_isInvertible k s _)
        (Stacks.PowerFamilyBridge.tensorPowerModuleIso X H m)))
  obtain ⟨z,a,b,c⟩ := anticanonicalPolarizedEulerFour s dim H anti ample
  have p0 : p.eval 0 = 1 := by simpa only [Int.cast_zero,z,Int.cast_one] using val 0
  have p1 : p.eval 1 = (h : ℚ) := by simpa only [Int.cast_one,a,h] using val 1
  have pm1 : p.eval (-1) = -1 := by
    simpa only [Int.cast_neg,Int.cast_one,b] using val (-1)
  have pm2 : p.eval (-2) = -(h : ℚ) := by
    simpa only [Int.cast_neg,Int.cast_ofNat,c,h] using val (-2)
  have formula := polynomial_of_four_euler_values p (Polynomial.natDegree_le_iff_degree_le.mpr degree)
    (h : ℚ) p0 p1 pm1 pm2 (n : ℚ)
  rw [val n] at formula
  rw [anticanonicalVolume_eq_twice_sections_sub_six s dim H anti ample]
  exact_mod_cast formula

/-- For nonnegative powers the Euler polynomial computes the dimension of actual global sections. -/
theorem anticanonical_sections (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X H) (n : ℕ) :
    12 * (Module.finrank k (globalSectionsOverField k s (tensorPowModule X H (n : ℤ))) : ℤ) =
      selfIntersectionNumber k s (𝟙 X) 3 dim.le H * (n : ℤ) * (n+1) * (2*(n : ℤ)+1) +
        12*(2*(n : ℤ)+1) := by
  let P := tensorPowModule X H (n : ℤ)
  letI : P.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k s P
  have e : linePowerEuler s H (n : ℤ) = (Module.finrank k (cohomologyOverField k s P 0) : ℤ) := by
    simpa only [pow_zero,one_mul] using recognitionEulerSingle s P 0
      (fun q hq => anticanonicalPowerHigherVanishing s dim H anti ample n q (Nat.pos_of_ne_zero hq))
  have eq := anticanonicalEuler s dim H anti ample (n : ℤ)
  rw [e, ← finrank_globalSectionsOverField k s P] at eq
  exact eq

/-- Dimensions in degrees one, two and three. In genus four these are 6, 20 and 49;
in genus five they are 7, 25 and 63. No restriction map in degree two or three
is assumed surjective. -/
theorem sectionRanks {d : ℤ} (v : AtVolume s dim d) :
    let A := sheafDual (canonicalBundle s)
    letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    2 * (Module.finrank k (globalSectionsOverField k s A) : ℤ) = d+6 ∧
    2 * (Module.finrank k (globalSectionsOverField k s (tensorPowModule X A 2)) : ℤ) = 5*d+10 ∧
    (Module.finrank k (globalSectionsOverField k s (tensorPowModule X A 3)) : ℤ) = 7*d+7 := by
  intro A
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  obtain ⟨ample,_,_,cube⟩ := v
  change selfIntersectionNumber k s (𝟙 X) 3 dim.le A = d at cube
  have one := anticanonicalVolume_eq_twice_sections_sub_six s dim A (Iso.refl A) ample
  have two := anticanonical_sections s dim A (Iso.refl A) ample 2
  have three := anticanonical_sections s dim A (Iso.refl A) ample 3
  rw [cube] at one two three
  change 12 * (Module.finrank k (globalSectionsOverField k s (tensorPowModule X A 2)) : ℤ) =
    d * 2 * (2+1) * (2*2+1) + 12*(2*2+1) at two
  change 12 * (Module.finrank k (globalSectionsOverField k s (tensorPowModule X A 3)) : ℤ) =
    d * 3 * (3+1) * (2*3+1) + 12*(2*3+1) at three
  exact ⟨by omega, by linarith only [two], by linarith only [three]⟩

end FanoThreefolds.PanelE.LowGenus
