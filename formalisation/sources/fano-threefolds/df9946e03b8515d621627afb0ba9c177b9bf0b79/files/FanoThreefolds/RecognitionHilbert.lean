import FanoThreefolds.RecognitionSectionsMember

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.Ample (tensorPowModule tensorPowModuleOneIso tensorPowModuleZeroIso)
universe u

namespace FanoThreefolds

@[instance_reducible] noncomputable local instance recognitionHilbertMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- The ordinary Euler function of the integral tensor powers is a cubic or lower-degree
rational polynomial on a proper threefold. -/
private theorem powerPolynomial {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (hd : topologicalKrullDim X = 3)
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] :
    letI (n : ℤ) : (tensorPowModule X H n).IsCoherent :=
      AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s (tensorPowModule X H n)
    ∃ p : Polynomial ℚ, p.natDegree ≤ 3 ∧ ∀ n : ℤ, p.eval (n : ℚ) =
      (eulerCharacteristic k s (tensorPowModule X H n) : ℚ) := by
  classical
  let O := SheafOfModules.unit X.ringCatSheaf
  let L := fun _ : Fin 1 => H
  letI (i : Fin 1) : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L i) :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule X H)
  letI : O.IsCoherent := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k s
  obtain ⟨q, deg, values⟩ := exists_eulerPolynomial_twistedSheaf_of_isProper k s L O inferInstance
  have bound : q.totalDegree ≤ 3 := by
    rcases deg with rfl | h
    · simp
    · have le := h.trans ((topologicalKrullDim_subspace_le X _).trans hd.le)
      exact_mod_cast le
  let p := MvPolynomial.uniqueAlgEquiv ℚ (Fin 1) q
  refine ⟨p, ?_, ?_⟩
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro a ha
    change (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1) q).coeff a = 0
    rw [MvPolynomial.coeff_uniqueAlgEquiv]
    by_contra hn
    have d := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hn)
    rw [Finsupp.sum_single_index rfl] at d
    omega
  · intro n
    letI := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s (tensorPowModule X H n)
    letI := twistedSheaf_isCoherent O L (fun _ => n)
    let N : X.Modules := Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 H n
    have e : twistedSheaf O L (fun _ => n) ≅ tensorPowModule X H n :=
      eqToIso (twistedSheaf_succ_eq O L (fun _ => n)) ≪≫
        (show (O ⊗ N : X.Modules) ≅ N from λ_ N) ≪≫
        Stacks.PowerFamilyBridge.tensorPowerModuleIso X H n
    have ev : p.eval₂ (RingHom.id ℚ) (n : ℚ) = q.eval₂ (RingHom.id ℚ) (fun _ => (n : ℚ)) :=
      MvPolynomial.eval₂_const_uniqueAlgEquiv
    rw [Polynomial.eval₂_id, MvPolynomial.eval₂_id] at ev
    exact ev.trans ((values (fun _ => n)).trans (congrArg (fun z : ℤ => (z : ℚ))
      (eulerCharacteristic_eq_of_iso k s e)))

/-- The complete Euler polynomial of the intrinsic polarization, including all negative twists. -/
theorem recognitionEulerPolynomial {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3) (n : ℤ) :
    letI := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s (tensorPowModule X H n)
    2 * eulerCharacteristic k s (tensorPowModule X H n) = (n+1)^3 + (n+1) := by
  let P := tensorPowModule X H
  letI (i : ℤ) : (P i).IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s _
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  obtain ⟨p, bound, val⟩ := powerPolynomial s hd H
  let χ := fun i : ℤ => eulerCharacteristic k s (P i)
  have z : χ 0 = 1 := by
    let O := SheafOfModules.unit X.ringCatSheaf
    letI : O.IsCoherent := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k s
    calc
      _ = eulerCharacteristic k s O := eulerCharacteristic_eq_of_iso k s (tensorPowModuleZeroIso X H)
      _ = _ := by
        rw [recognitionEulerSingle s O 0 (fun q hq => recognitionStructureCohomology s hd H ample square q
          (Nat.pos_of_ne_zero hq)), pow_zero, one_mul, recognitionConstantRank s, Nat.cast_one]
  have m₁ : χ (-1) = 0 := by
    haveI : Subsingleton (cohomologyOverField k s (P (-1)) 0) :=
      recognitionNegativeCohomology s hd (P 1)
        (Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H 1 (by decide)
          ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).mp ample))
        (recognitionInversePowerIsoDual H 1).some 0 (by decide)
    apply (recognitionEulerInversePower s hd H ample square 1 (by decide)).trans
    change -(Module.finrank k (cohomologyOverField k s (P (-1)) 0) : ℤ) = 0
    simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, neg_zero]
  have m₂ : χ (-2) = -1 := recognitionEulerInverseSquare s hd H ample square
  have m₃ : χ (-3) = -5 := by
    have third := recognitionInverseCubeEuler s hd H cube
    change χ (-3) - 3 * χ (-2) + 3 * χ (-1) - χ 0 = -3 at third
    omega
  have expansion (x : ℚ) : p.eval x = p.coeff 0 + p.coeff 1 * x + p.coeff 2 * x^2 + p.coeff 3 * x^3 := by
    rw [Polynomial.eval_eq_sum_range' (n := 4) (by omega : p.natDegree < 4) x]
    simp [Finset.sum_range_succ]
  have sample (j : ℤ) : p.coeff 0 + p.coeff 1 * (j : ℚ) + p.coeff 2 * (j : ℚ)^2 + p.coeff 3 * (j : ℚ)^3 = (χ j : ℚ) :=
    (expansion j).symm.trans (val j)
  have a := sample 0
  have b := sample (-1)
  have c := sample (-2)
  have d := sample (-3)
  rw [z] at a
  rw [m₁] at b
  rw [m₂] at c
  rw [m₃] at d
  norm_num at a b c d
  have h₁ : p.coeff 1 = 2 := by linarith
  have h₂ : p.coeff 2 = 3/2 := by linarith
  have h₃ : p.coeff 3 = 1/2 := by linarith
  have v := sample n
  rw [a, h₁, h₂, h₃] at v
  change 2 * χ n = (n + 1)^3 + (n + 1)
  exact_mod_cast (by linarith only [v] : 2 * (χ n : ℚ) = ((n : ℚ) + 1)^3 + (n + 1))

/-- Kodaira vanishing identifies the same polynomial with actual section dimensions
in every nonnegative degree. -/
theorem recognitionHilbertFunction {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3) (n : ℕ) :
    2 * (Module.finrank k (globalSectionsOverField k s (tensorPowModule X H (n : ℤ))) : ℤ) =
      ((n : ℤ) + 1)^3 + (n + 1) := by
  let P := tensorPowModule X H
  letI := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s (P (n : ℤ))
  have pos := Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H (n+2) (by omega)
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).mp ample)
  let shift := (recognitionCanonicalTensorPowerIso s hd H square ((n+2 : ℕ) : ℤ)).some ≪≫
    eqToIso (congrArg P (by omega : ((n+2 : ℕ) : ℤ) - 2 = (n : ℤ)))
  have van (q : ℕ) (hq : q ≠ 0) := recognitionCanonicalTwistVanishing s hd
    (P ((n+2 : ℕ) : ℤ)) pos shift q (Nat.pos_of_ne_zero hq)
  have e := recognitionEulerSingle s (P (n : ℤ)) 0 van
  simp only [pow_zero, one_mul] at e
  rw [finrank_globalSectionsOverField, ← e]
  exact recognitionEulerPolynomial s hd H ample square cube n

end FanoThreefolds
