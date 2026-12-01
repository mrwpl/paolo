import Negativity.ProjectivitySemanticStacksOrderComparison
import Negativity.ProjectivitySemanticStacksStalkLattice
import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.FirstChernClassInjective

/-! At a prime divisor, a rational multiple of a regular meromorphic section
lies in the invertible sheaf's stalk exactly when the same rational function
lies in the associated Cartier fractional-ideal stalk. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

attribute [local instance] isQuasicoherent_of_isInvertible

set_option backward.isDefEq.respectTransparency false in
theorem CartierPresentation.stacks_meromorphic_stalk_lattice_iff
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (L : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property L]
    (s : MeromorphicSection Y.sheaf L)
    (hs : IsRegularMeromorphicSection Y.sheaf L s)
    (P : CartierPresentation (stacksWeilToQWeil
      (oldWeilToNew (weilDivisorOfMeromorphicSection Y L s hs))))
    (Z : PrimeDivisor Y) (v : Y.functionField) :
    (∃ m : L.presheaf.stalk Z.genericPoint,
      L.presheaf.stalkSpecializes
        ((genericPoint_spec Y).specializes trivial) m =
        v • meromorphicGenericValue Y L s) ↔
      v * P.equation Z.genericPoint ∈
        stalkRegularSubring Y Z.genericPoint := by
  let z := Z.genericPoint
  let c := P.equation z
  let η := genericPoint Y
  let R := Y.presheaf.stalk z
  let K := Y.functionField
  letI : Module R (L.presheaf.stalk z) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := Y.presheaf) L.val z
  letI : Module K (L.presheaf.stalk η) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := Y.presheaf) L.val η
  let ρ : L.presheaf.stalk z ⟶ L.presheaf.stalk η :=
    L.presheaf.stalkSpecializes
      ((genericPoint_spec Y).specializes (Set.mem_univ z))
  let α := algebraMap R K
  let sη := meromorphicGenericValue Y L s
  have hc : c ≠ 0 := P.equation_ne_zero z
  obtain ⟨m, hm, u, hu, heq⟩ :=
    exists_isUnit_smul_stalkSpecializes_eq Y L s hs c hc Z
      (P.stacks_meromorphic_order_eq_equation L s hs Z)
  have hsη : sη ≠ 0 := meromorphicGenericValue_ne_zero Y L s hs
  have hρm : ρ m ≠ 0 := by
    intro h0
    have hne : c⁻¹ • sη ≠ 0 := smul_ne_zero (inv_ne_zero hc) hsη
    apply hne
    rw [heq, h0, smul_zero]
  have hspec (r : R) (n : L.presheaf.stalk z) :
      ρ (r • n) = α r • ρ n := by
    dsimp only [ρ, α]
    rw [algebraMap_functionField_eq_stalkSpecializes]
    exact Stacks.ModuleStalkSpecialization.stalkSpecializes_smul L
      ((genericPoint_spec Y).specializes (Set.mem_univ z)) r n
  have hseq : sη = (c * α u) • ρ m := by
    calc
      sη = c • (c⁻¹ • sη) := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
      _ = c • (α u • ρ m) := by rw [heq]
      _ = (c * α u) • ρ m := by rw [smul_smul]
  constructor
  · rintro ⟨n, hn⟩
    have hnm : n ∈ Submodule.span R {m} := by rw [hm]; exact Submodule.mem_top
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hnm
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    have hcoeff : α r = (v * c) * α u := by
      apply smul_left_injective K hρm
      calc
        α r • ρ m = ρ (r • m) := (hspec r m).symm
        _ = ρ n := by rw [hr]
        _ = v • sη := hn
        _ = ((v * c) * α u) • ρ m := by rw [hseq, smul_smul, mul_assoc]
    refine ⟨r * w, ?_⟩
    calc
      α (r * w) = α r * α w := map_mul _ _ _
      _ = ((v * c) * α u) * α w := by rw [hcoeff]
      _ = v * c := by rw [mul_assoc, ← map_mul, hw, map_one, mul_one]
  · rintro ⟨r, hr⟩
    refine ⟨(r * u) • m, ?_⟩
    calc
      ρ ((r * u) • m) = α (r * u) • ρ m := hspec (r * u) m
      _ = ((v * c) * α u) • ρ m := by rw [map_mul, hr]
      _ = v • sη := by rw [hseq, smul_smul, mul_assoc]

/-- The two actual codimension-one stalk lattices agree after using the
regular meromorphic section as the generic coordinate for `L`. -/
theorem CartierPresentation.stacks_meromorphic_associated_lattice_iff
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (L : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property L]
    (s : MeromorphicSection Y.sheaf L)
    (hs : IsRegularMeromorphicSection Y.sheaf L s)
    (P : CartierPresentation (stacksWeilToQWeil
      (oldWeilToNew (weilDivisorOfMeromorphicSection Y L s hs))))
    (Z : PrimeDivisor Y) (v : Y.functionField) :
    letI : Nonempty (⊤ : Y.Opens) :=
      ⟨⟨genericPoint Y, Set.mem_univ _⟩⟩
    (∃ m : L.presheaf.stalk Z.genericPoint,
      L.presheaf.stalkSpecializes
        ((genericPoint_spec Y).specializes trivial) m =
        v • meromorphicGenericValue Y L s) ↔
      (∃ n : P.associatedModuleSheaf.presheaf.stalk Z.genericPoint,
        Stacks.AlgebraicGeometry.ReflexiveModules.stalkMapOfHom
          P.meromorphicSheafSubmodule.ι Z.genericPoint n =
            (meromorphicSheaf Y).presheaf.germ ⊤ Z.genericPoint
              (Set.mem_univ Z.genericPoint)
              (meromorphicSectionOfValue Y ⊤ v)) := by
  letI : Nonempty (⊤ : Y.Opens) :=
    ⟨⟨genericPoint Y, Set.mem_univ _⟩⟩
  exact (P.stacks_meromorphic_stalk_lattice_iff L s hs Z v).trans
    (P.rational_in_stalk_lattice_iff Z.genericPoint v).symm

end Negativity
