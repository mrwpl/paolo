import FanoThreefolds.DegreeOneSectionRingDimensions
import FanoThreefolds.PanelEImageGeometry
import StacksFrontier.AlgebraicGeometry.Picard.CurveLineBundles.RiemannRoch

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.Ample (tensorPowModule)

universe u
namespace FanoThreefolds.PanelE.LowGenus

attribute [local instance] recognitionDivisorInvertible

/-- Restriction to a Cartier section gives an upper bound without any vanishing of H¹
on the ambient variety, which is useful on singular scheme images. -/
theorem sectionRank_regularCut_le {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [IsProper p] (L : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Y L] (t : L.sections)
    (reg : IsRegularSection Y.sheaf.obj Y.ringCatSheaf.property t) (n : ℤ) :
    let D := zeroScheme Y L (t.eval (op ⊤))
    let i := D.subschemeι
    let M := (Scheme.Modules.pullback i).obj L
    letI := isInvertible_pullbackObj i L
    Module.finrank k (cohomologyOverField k p (tensorPowModule Y L n) 0) ≤
      Module.finrank k (cohomologyOverField k p (tensorPowModule Y L (n-1)) 0) +
      Module.finrank k (cohomologyOverField k (i ≫ p) (tensorPowModule D.subscheme M n) 0) := by
  intro D i M
  letI := isInvertible_pullbackObj i L
  let A := tensorPowModule Y L (n-1)
  let B := tensorPowModule Y L n
  let C := tensorPowModule D.subscheme M n
  letI : A.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k p A
  letI : B.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k p B
  letI : C.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k (i ≫ p) C
  letI := finiteDimensional_cohomologyOverField_of_isProper k p A 0
  letI := finiteDimensional_cohomologyOverField_of_isProper k p B 0
  obtain ⟨a,b,w,seq⟩ := DegreeOneResume.regularPowerCutSequence L t reg n
  letI : ((Scheme.Modules.pushforward i).obj C).IsCoherent :=
    Stacks.AlgebraicGeometry.ProperMapping.isCoherent_X₃_of_shortExact_modules seq inferInstance inferInstance
  letI := finiteDimensional_cohomologyOverField_of_isProper k p ((Scheme.Modules.pushforward i).obj C) 0
  obtain ⟨_,inj,exc,_,_⟩ := exists_cohomologyOverField_longExactSequence k p seq
  let a₀ := (cohomologyOverFieldMap k p a 0).hom
  let b₀ := (cohomologyOverFieldMap k p b 0).hom
  have ker : LinearMap.ker b₀ = LinearMap.range a₀ := LinearMap.exact_iff.mp (exc 0)
  have rank := b₀.finrank_range_add_finrank_ker
  rw [ker,LinearMap.finrank_range_of_inj inj] at rank
  have bound := (LinearMap.range b₀).finrank_le
  change Module.finrank k (cohomologyOverField k p B 0) ≤
    Module.finrank k (cohomologyOverField k p A 0) + Module.finrank k (cohomologyOverField k (i ≫ p) C 0)
  rw [finrank_cohomologyOverField_pushforward_of_isClosedImmersion k i p C 0]
  calc
    _ = Module.finrank k (LinearMap.range b₀) + Module.finrank k (cohomologyOverField k p A 0) :=
      rank.symm
    _ = Module.finrank k (cohomologyOverField k p A 0) + Module.finrank k (LinearMap.range b₀) :=
      Nat.add_comm _ _
    _ ≤ _ := Nat.add_le_add_left bound _

/-- An actual nonnegative power on an integral hyperplane curve has at most
one plus its degree many sections, over its original algebraically closed field. -/
theorem curvePower_sectionBound {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}}
    [IsIntegral C] (q : C ⟶ Spec (.of k)) [IsProper q] (dim : topologicalKrullDim C = 1)
    (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L]
    (nonneg : 0 ≤ invertibleCurveDegree k q dim.le L) (n : ℕ) :
    (Module.finrank k (cohomologyOverField k q (tensorPowModule C L (n : ℤ)) 0) : ℤ) ≤
      n * invertibleCurveDegree k q dim.le L + 1 := by
  letI : IsVariety k q := { toIsIntegral := inferInstance }
  letI : IsCurve k q := (isCurve_iff k q).mpr ⟨inferInstance,dim⟩
  letI : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop) := fixedConstants_iso q (recognitionConstantRank q)
  let T := tensorPowModule C L (n : ℤ)
  letI : SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 T :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule C T)
  have eq : invertibleCurveDegree k q dim.le T = n * invertibleCurveDegree k q dim.le L := by
    rw [← invertibleCurveDegree_eq_of_iso k q dim.le
      (Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso C L (n : ℤ)),
      invertibleCurveDegree_tensorPower_eq_mul_of_isCurve]
  have pos : 0 ≤ invertibleCurveDegree k q dim.le T := by rw [eq]; positivity
  exact (finrank_cohomologyOverField_zero_le_invertibleCurveDegree_add_one k q dim.le T pos).trans_eq
    (congrArg (· + 1) eq)

end FanoThreefolds.PanelE.LowGenus
