import FanoThreefolds.QuadricsNumericsPolynomial
import FanoThreefolds.QuadricsProposal
import FanoThreefolds.RecognitionSectionsMember

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.Ample (tensorPowModule tensorPowModuleOneIso tensorPowModuleZeroIso)
universe u

namespace FanoThreefolds

@[instance_reducible] noncomputable local instance quadricsNumericsMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

attribute [local instance] recognitionDivisorInvertible

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
  (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (hd : topologicalKrullDim X = 3)
  (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] (ample : Scheme.Modules.IsAmple X H)
  (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))

include hd ample square in
/-- Three consecutive values and the intersection-theoretic leading coefficient
determine the ordinary Euler characteristic at every integer twist. -/
theorem indexTwoEulerPolynomial (n : ℤ) :
    let d := selfIntersectionNumber k s (𝟙 X) 3 hd.le H
    let P := tensorPowModule X H
    letI := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s (P n)
    6 * eulerCharacteristic k s (P n) = d*n*(n+1)*(n+2) + 6*(n+1) := by
  let d := selfIntersectionNumber k s (𝟙 X) 3 hd.le H
  let P := tensorPowModule X H
  letI (j : ℤ) : (P j).IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s _
  let χ (j : ℤ) := eulerCharacteristic k s (P j)
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  obtain ⟨p,deg,values,leading⟩ := tensorEulerPolynomialWithDegree s 3 hd H
  have bound : p.natDegree ≤ 3 := Polynomial.natDegree_le_iff_degree_le.mpr deg
  have lead : (d : ℚ) = 6 * p.coeff 3 := by
    simpa only [show Nat.factorial 3 = 6 by decide, Nat.cast_ofNat] using leading
  have val (j : ℤ) : p.eval (j : ℚ) = (χ j : ℚ) := by
    let N := Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 H j
    let e : N ≅ P j := Stacks.PowerFamilyBridge.tensorPowerModuleIso X H j
    exact (values j).trans (congrArg (fun z : ℤ => (z : ℚ))
      (@eulerCharacteristic_eq_of_iso k _ X s _ N (P j)
        (AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s N)
        (AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s (P j)) e))
  have zero : χ 0 = 1 := by
    let O := SheafOfModules.unit X.ringCatSheaf
    letI : O.IsCoherent := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k s
    calc
      _ = eulerCharacteristic k s O := eulerCharacteristic_eq_of_iso k s (tensorPowModuleZeroIso X H)
      _ = _ := by
        rw [recognitionEulerSingle s O 0 (fun q hq => recognitionStructureCohomology s hd H ample square q
          (Nat.pos_of_ne_zero hq)), pow_zero, one_mul, recognitionConstantRank s, Nat.cast_one]
  have negOne : χ (-1) = 0 := by
    letI : Subsingleton (cohomologyOverField k s (P (-1)) 0) :=
      recognitionNegativeCohomology s hd (P 1)
        (Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H 1 (by decide)
          ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).mp ample))
        (recognitionInversePowerIsoDual H 1).some 0 (by decide)
    apply (recognitionEulerInversePower s hd H ample square 1 (by decide)).trans
    change -(Module.finrank k (cohomologyOverField k s (P (-1)) 0) : ℤ) = 0
    simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, neg_zero]
  have negTwo : χ (-2) = -1 := recognitionEulerInverseSquare s hd H ample square
  have expansion (x : ℚ) : p.eval x = p.coeff 0 + p.coeff 1*x + p.coeff 2*x^2 + p.coeff 3*x^3 := by
    rw [Polynomial.eval_eq_sum_range' (n := 4) (by omega : p.natDegree < 4) x]
    simp [Finset.sum_range_succ]
  have sample (j : ℤ) := (expansion j).symm.trans (val j)
  have a := sample 0
  have b := sample (-1)
  have c := sample (-2)
  rw [zero] at a
  rw [negOne] at b
  rw [negTwo] at c
  norm_num at a b c
  have coef1 : p.coeff 1 = (d : ℚ)/3 + 1 := by linarith
  have coef2 : p.coeff 2 = (d : ℚ)/2 := by linarith
  have coef3 : p.coeff 3 = (d : ℚ)/6 := by linarith
  have v := sample n
  rw [a, coef1, coef2, coef3] at v
  change 6 * χ n = d*n*(n+1)*(n+2) + 6*(n+1)
  exact_mod_cast (by linear_combination -6 * v :
    6 * (χ n : ℚ) = (d : ℚ)*n*(n+1)*(n+2) + 6*(n+1))

include hd ample square in
/-- For nonnegative twists Kodaira identifies this polynomial with the dimension of
the actual space of sections over the coefficient field. -/
theorem indexTwoHilbertFunction (m : ℕ) :
    let d := selfIntersectionNumber k s (𝟙 X) 3 hd.le H
    let n : ℤ := m
    6 * (Module.finrank k (globalSectionsOverField k s (tensorPowModule X H n)) : ℤ) =
      d*n*(n+1)*(n+2) + 6*(n+1) := by
  let P := tensorPowModule X H
  letI := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s (P (m : ℤ))
  have pos := Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H (m+2) (by omega)
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).mp ample)
  let shift := (recognitionCanonicalTensorPowerIso s hd H square ((m+2 : ℕ) : ℤ)).some ≪≫
    eqToIso (congrArg P (by omega : ((m+2 : ℕ) : ℤ) - 2 = (m : ℤ)))
  have van (q : ℕ) (hq : q ≠ 0) := recognitionCanonicalTwistVanishing s hd
    (P ((m+2 : ℕ) : ℤ)) pos shift q (Nat.pos_of_ne_zero hq)
  have e := recognitionEulerSingle s (P (m : ℤ)) 0 van
  simp only [pow_zero, one_mul] at e
  change 6 * (Module.finrank k (globalSectionsOverField k s (P (m : ℤ))) : ℤ) = _
  rw [finrank_globalSectionsOverField, ← e]
  exact indexTwoEulerPolynomial s hd H ample square m

include hd ample square in
/-- The supplied polarization itself has exactly d+2 independent sections. -/
theorem indexTwoSectionCount :
    (Module.finrank k (globalSectionsOverField k s H) : ℤ) =
      selfIntersectionNumber k s (𝟙 X) 3 hd.le H + 2 := by
  have h := indexTwoHilbertFunction s hd H ample square 1
  have eq : Module.finrank k (globalSectionsOverField k s (tensorPowModule X H 1)) =
      Module.finrank k (globalSectionsOverField k s H) := by
    rw [finrank_globalSectionsOverField, finrank_globalSectionsOverField]
    exact finrank_cohomologyOverField_eq_of_iso k s (tensorPowModuleOneIso X H) 0
  norm_num at h
  change 6 * (Module.finrank k (globalSectionsOverField k s (tensorPowModule X H ((1 : ℕ) : ℤ))) : ℤ) =
    selfIntersectionNumber k s (𝟙 X) 3 hd.le H * 2 * 3 + 12 at h
  rw [show ((1 : ℕ) : ℤ) = 1 from rfl, eq] at h
  omega

theorem indexTwoHilbertStatement_proved : IndexTwoHilbertStatement.{u} := by
  intro k _ _ _ X s _ _ hd H _ ample square
  refine ⟨indexTwoEulerPolynomial s hd H ample square, indexTwoHilbertFunction s hd H ample square,
    indexTwoSectionCount s hd H ample square, ?_⟩
  have h := indexTwoHilbertFunction s hd H ample square 2
  norm_num at h
  change 6 * (Module.finrank k (globalSectionsOverField k s (tensorPowModule X H ((2 : ℕ) : ℤ))) : ℤ) =
    selfIntersectionNumber k s (𝟙 X) 3 hd.le H * 2 * 3 * 4 + 18 at h
  rw [show ((2 : ℕ) : ℤ) = 2 from rfl] at h
  change (Module.finrank k (globalSectionsOverField k s (tensorPowModule X H (2 : ℤ))) : ℤ) =
    4 * selfIntersectionNumber k s (𝟙 X) 3 hd.le H + 3
  omega

end FanoThreefolds
