import FanoThreefolds.CubicProposal
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Additivity

open CategoryTheory AlgebraicGeometry TopologicalSpace MonoidalCategory
open Stacks.SheafOfModules.Invertible

universe u
namespace FanoThreefolds

@[instance_reducible] noncomputable local instance intersectionModulesMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

private theorem indicatorTwistIso {X : Scheme.{u}} (T : ℤ → X.Modules) (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] (one : L ≅ T 1)
    (mul : ∀ z : ℤ, T z ⊗ T 1 ≅ T (z + 1)) (d : ℕ) :
    ∀ (v : Fin d → ℤ), (∀ i, v i = 0 ∨ v i = 1) →
      ∀ (M : X.Modules) (a : ℤ), (M ≅ T a) →
        Nonempty (twistedSheaf M (fun _ : Fin d => L) v ≅ T (a + ∑ i, v i)) := by
  induction d with
  | zero =>
    intro v _ M a e
    change Nonempty (M ≅ T (a + ∑ i : Fin 0, v i))
    simpa using (show Nonempty (M ≅ T a) from ⟨e⟩)
  | succ d ih =>
    intro v hv M a e
    let N := M ⊗ tensorPower X.presheaf X.ringCatSheaf.2 L (v 0)
    obtain ⟨eN⟩ : Nonempty (N ≅ T (a + v 0)) := by
      change Nonempty (M ⊗ tensorPower X.presheaf X.ringCatSheaf.2 L (v 0) ≅ T (a + v 0))
      rcases hv 0 with h | h
      · rw [h, add_zero]
        exact ⟨(ρ_ M) ≪≫ e⟩
      · rw [h]
        exact ⟨tensorProductIso X.presheaf X.ringCatSheaf.2 e
          (tensorPowerOneIso X.presheaf X.ringCatSheaf.2 L ≪≫ one) ≪≫ mul a⟩
    obtain ⟨rest⟩ := ih (fun i => v i.succ) (fun i => hv i.succ) N (a + v 0) eN
    exact ⟨eqToIso (twistedSheaf_succ_eq M (fun _ : Fin (d + 1) => L) v) ≪≫ rest ≪≫
      eqToIso (congrArg T (by rw [Fin.sum_univ_succ v, add_assoc]))⟩

/-- The cube of an invertible sheaf is the third finite difference of the actual Euler
characteristics of the twists of degrees zero through three. -/
theorem selfIntersectionCube_eq_euler {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (hd : topologicalKrullDim X ≤ (3 : ℕ))
    (T : ℤ → X.Modules) [∀ a, (T a).IsCoherent] [Stacks.Ample.IsInvertibleModule X (T 1)]
    (zero : T 0 ≅ 𝟙_ X.Modules) (mul : ∀ a : ℤ, T a ⊗ T 1 ≅ T (a + 1)) :
    selfIntersectionNumber k s (𝟙 X) 3 hd (T 1) =
      eulerCharacteristic k s (T 3) - 3 * eulerCharacteristic k s (T 2) +
      3 * eulerCharacteristic k s (T 1) - eulerCharacteristic k s (T 0) := by
  classical
  let χ (a : ℤ) := eulerCharacteristic k s (T a)
  let L := (Scheme.Modules.pullback (𝟙 X)).obj (T 1)
  letI : Stacks.Ample.IsInvertibleModule X L := isInvertible_pullbackObj (𝟙 X) (T 1)
  have value (U : Finset (Fin 3)) :
      @eulerCharacteristic k _ X (𝟙 X ≫ s) _ (twistedSheaf (SheafOfModules.unit X.ringCatSheaf)
        (fun _ : Fin 3 => L) (fun i => if i ∈ U then 1 else 0))
        (isCoherent_twistedSheafUnitPullback k s (𝟙 X) (fun _ : Fin 3 => T 1) _) = χ U.card := by
    let v (i : Fin 3) : ℤ := if i ∈ U then 1 else 0
    have hval : ∀ i, v i = 0 ∨ v i = 1 := by intro i; by_cases h : i ∈ U <;> simp [v, h]
    obtain ⟨e⟩ := indicatorTwistIso T L ((Scheme.Modules.pullbackId X).app _) mul 3 v hval
      (SheafOfModules.unit X.ringCatSheaf) 0 zero.symm
    have hcard : (0 : ℤ) + ∑ i, v i = (U.card : ℤ) := by simp [v, Finset.sum_boole]
    let e' := e ≪≫ eqToIso (congrArg T hcard)
    letI := isCoherent_twistedSheafUnitPullback k s (𝟙 X) (fun _ : Fin 3 => T 1) v
    exact (eulerCharacteristic_eq_of_iso k (𝟙 X ≫ s) e').trans (by simp [χ])
  rw [selfIntersectionNumber, intersectionNumber_eq_sum_eulerCharacteristic]
  calc
    _ = ∑ U : Finset (Fin 3), (-1 : ℤ) ^ (3 - U.card) * χ U.card :=
      Finset.sum_congr rfl fun U _ => congrArg ((-1 : ℤ) ^ (3 - U.card) * ·) (value U)
    _ = χ 3 - 3 * χ 2 + 3 * χ 1 - χ 0 := by
      rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card
        (fun m : ℕ => (-1 : ℤ) ^ (3 - m) * χ m)]
      norm_num [Finset.sum_range_succ, nsmul_eq_mul, Nat.choose] <;> ring

end FanoThreefolds
