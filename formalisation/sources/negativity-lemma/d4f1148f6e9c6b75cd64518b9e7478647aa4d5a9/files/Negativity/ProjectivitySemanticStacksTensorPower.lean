import Negativity.ProjectivitySemanticStacksSheafIso
import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.TensorSection
import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower

/-! Regular meromorphic sections on actual tensor powers of an invertible
sheaf, with divisors computed by tensor multiplication. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

attribute [local instance] isQuasicoherent_of_isInvertible

private instance stacksAmpleInvertible_of_algebraicGeometry
    {Y : Scheme.{u}} (L : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property L] :
    Stacks.Ample.IsInvertibleModule Y L := by
  change AlgebraicGeometry.SheafOfModules.IsInvertible
    Y.sheaf.obj Y.ringCatSheaf.property L
  infer_instance

private instance stacksTensorPower_algebraicGeometryInvertible
    {Y : Scheme.{u}} (L : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Y L] (n : ℤ) :
    AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property (Stacks.Ample.tensorPowModule Y L n) := by
  change Stacks.Ample.IsInvertibleModule Y (Stacks.Ample.tensorPowModule Y L n)
  infer_instance

private instance stacksTensorProduct_algebraicGeometryInvertible
    {Y : Scheme.{u}} (A B : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property A]
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property B] :
    AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property (Scheme.Modules.tensorObj A B) := by
  have : Stacks.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property A :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ inferInstance
  have : Stacks.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property B :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ inferInstance
  exact (Stacks.SheafOfModules.isInvertible_tensorSheaf
    Y.sheaf.obj Y.ringCatSheaf.property A B).toAlgebraicGeometry

def stacksTensorPowerOneSection
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (L : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property L]
    (s : MeromorphicSection Y.sheaf L) :
    MeromorphicSection Y.sheaf (Stacks.Ample.tensorPowModule Y L 1) :=
  mapMeromorphicSection L (Stacks.Ample.tensorPowModule Y L 1)
    (Stacks.Ample.tensorPowModuleOneIso Y L).symm.hom s

theorem stacksTensorPowerOneSection_regular
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (L : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property L]
    (s : MeromorphicSection Y.sheaf L)
    (hs : IsRegularMeromorphicSection Y.sheaf L s) :
    IsRegularMeromorphicSection Y.sheaf (Stacks.Ample.tensorPowModule Y L 1)
      (stacksTensorPowerOneSection L s) :=
  isRegularMeromorphicSection_mapMeromorphicSection L
    (Stacks.Ample.tensorPowModule Y L 1)
    (Stacks.Ample.tensorPowModuleOneIso Y L).symm s hs

theorem stacksTensorPowerOneSection_divisor
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (L : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property L]
    (s : MeromorphicSection Y.sheaf L)
    (hs : IsRegularMeromorphicSection Y.sheaf L s) :
    weilDivisorOfMeromorphicSection Y (Stacks.Ample.tensorPowModule Y L 1)
      (stacksTensorPowerOneSection L s)
      (stacksTensorPowerOneSection_regular L s hs) =
        weilDivisorOfMeromorphicSection Y L s hs := by
  exact (weilDivisorOfMeromorphicSection_mapMeromorphicSection L
    (Stacks.Ample.tensorPowModule Y L 1)
    (Stacks.Ample.tensorPowModuleOneIso Y L).symm s hs).symm

/-- The actual regular meromorphic section on each positive tensor power,
obtained by tensor multiplication and transport through the power-addition iso. -/
def stacksTensorPowerRegularSection
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (L : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property L]
    (s : MeromorphicSection Y.sheaf L)
    (hs : IsRegularMeromorphicSection Y.sheaf L s) (n : ℕ) :
    {t : MeromorphicSection Y.sheaf
      (Stacks.Ample.tensorPowModule Y L ((n + 1 : ℕ) : ℤ)) //
      IsRegularMeromorphicSection Y.sheaf
        (Stacks.Ample.tensorPowModule Y L ((n + 1 : ℕ) : ℤ)) t} := by
  induction n with
  | zero =>
      exact ⟨stacksTensorPowerOneSection L s,
        stacksTensorPowerOneSection_regular L s hs⟩
  | succ n ih =>
      let A := Stacks.Ample.tensorPowModule Y L ((n + 1 : ℕ) : ℤ)
      let B := Stacks.Ample.tensorPowModule Y L 1
      let t := tensorMeromorphicSection Y A B ih.1
        (stacksTensorPowerOneSection L s)
      have ht : IsRegularMeromorphicSection Y.sheaf (Scheme.Modules.tensorObj A B) t :=
        isRegularMeromorphicSection_tensorMeromorphicSection Y A B ih.1
          (stacksTensorPowerOneSection L s) ih.2
          (stacksTensorPowerOneSection_regular L s hs)
      let e := Stacks.Ample.tensorPowModuleAddIso Y L ((n + 1 : ℕ) : ℤ) 1
      have hregular := isRegularMeromorphicSection_mapMeromorphicSection
        (Scheme.Modules.tensorObj A B)
        (Stacks.Ample.tensorPowModule Y L (((n + 1 : ℕ) : ℤ) + 1)) e t ht
      have hcast : (((Nat.succ n) + 1 : ℕ) : ℤ) =
          (((n + 1 : ℕ) : ℤ) + 1) := by omega
      rw [hcast]
      exact ⟨mapMeromorphicSection (Scheme.Modules.tensorObj A B)
        (Stacks.Ample.tensorPowModule Y L (((n + 1 : ℕ) : ℤ) + 1)) e.hom t,
        hregular⟩

/-- Tensor multiplication makes the divisor of the section in positive
degree exactly the corresponding natural multiple of the original divisor. -/
def stacksTensorPowerRegularDivisorSection
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (L : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property L]
    (s : MeromorphicSection Y.sheaf L)
    (hs : IsRegularMeromorphicSection Y.sheaf L s) (n : ℕ) :
    {t : MeromorphicSection Y.sheaf
      (Stacks.Ample.tensorPowModule Y L ((n + 1 : ℕ) : ℤ)) //
      ∃ ht : IsRegularMeromorphicSection Y.sheaf
        (Stacks.Ample.tensorPowModule Y L ((n + 1 : ℕ) : ℤ)) t,
        weilDivisorOfMeromorphicSection Y
          (Stacks.Ample.tensorPowModule Y L ((n + 1 : ℕ) : ℤ)) t ht =
          (n + 1) • weilDivisorOfMeromorphicSection Y L s hs} := by
  classical
  induction n with
  | zero =>
      refine ⟨stacksTensorPowerOneSection L s,
        stacksTensorPowerOneSection_regular L s hs, ?_⟩
      simpa using stacksTensorPowerOneSection_divisor L s hs
  | succ n ih =>
      let sn := ih.1
      let hsn := Classical.choose ih.2
      have hdiv := Classical.choose_spec ih.2
      let A := Stacks.Ample.tensorPowModule Y L ((n + 1 : ℕ) : ℤ)
      let B := Stacks.Ample.tensorPowModule Y L 1
      let s1 := stacksTensorPowerOneSection L s
      let hs1 := stacksTensorPowerOneSection_regular L s hs
      let t := tensorMeromorphicSection Y A B sn s1
      have ht : IsRegularMeromorphicSection Y.sheaf (Scheme.Modules.tensorObj A B) t :=
        isRegularMeromorphicSection_tensorMeromorphicSection Y A B sn s1 hsn hs1
      let e := Stacks.Ample.tensorPowModuleAddIso Y L ((n + 1 : ℕ) : ℤ) 1
      let tn := mapMeromorphicSection (Scheme.Modules.tensorObj A B)
        (Stacks.Ample.tensorPowModule Y L (((n + 1 : ℕ) : ℤ) + 1)) e.hom t
      have htn : IsRegularMeromorphicSection Y.sheaf
          (Stacks.Ample.tensorPowModule Y L (((n + 1 : ℕ) : ℤ) + 1)) tn :=
        isRegularMeromorphicSection_mapMeromorphicSection
          (Scheme.Modules.tensorObj A B)
          (Stacks.Ample.tensorPowModule Y L (((n + 1 : ℕ) : ℤ) + 1)) e t ht
      have hcast : (((Nat.succ n) + 1 : ℕ) : ℤ) =
          (((n + 1 : ℕ) : ℤ) + 1) := by omega
      rw [hcast]
      refine ⟨tn, htn, ?_⟩
      calc
        weilDivisorOfMeromorphicSection Y
            (Stacks.Ample.tensorPowModule Y L (((n + 1 : ℕ) : ℤ) + 1)) tn htn =
          weilDivisorOfMeromorphicSection Y (Scheme.Modules.tensorObj A B) t ht :=
            (weilDivisorOfMeromorphicSection_mapMeromorphicSection
              (Scheme.Modules.tensorObj A B)
              (Stacks.Ample.tensorPowModule Y L (((n + 1 : ℕ) : ℤ) + 1))
              e t ht).symm
        _ = weilDivisorOfMeromorphicSection Y A sn hsn +
              weilDivisorOfMeromorphicSection Y B s1 hs1 :=
            weilDivisorOfMeromorphicSection_tensorMeromorphicSection Y A B sn s1 hsn hs1
        _ = (Nat.succ n + 1) • weilDivisorOfMeromorphicSection Y L s hs := by
          rw [hdiv, stacksTensorPowerOneSection_divisor L s hs]
          simp [Nat.succ_eq_add_one, add_nsmul]

end Negativity
