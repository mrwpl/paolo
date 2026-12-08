import FanoThreefolds.PanelEPointGenericJets
import FanoThreefolds.PanelEPointCurveDegree
import FanoThreefolds.PanelEResidualClosedObstruction

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible

/-- On the original threefold the locus where the complete anticanonical base
ideal needs more than two generators is finite, or it contains an integral
degree-one curve on which every section vanishes to second order. -/
theorem anticanonical_badStalks_finite_or_doubled_degreeOneCurve
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [v : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI line := PanelG.threefoldAnticanonicalInvertible s dim
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 line
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ L : X.picardGroup, X.picardClass A cls = r • L} 1 →
    let bad := {x : X | ¬ ∃ a b : X.presheaf.stalk x,
      AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal A) x = Ideal.span {a,b}}
    bad.Finite ∨ ∃ B : X.IdealSheafData, IsIntegral B.subscheme ∧
      ∃ d : topologicalKrullDim B.subscheme = 1, (B.support : Set X) ⊆ bad ∧
        (∀ x ∈ B.support, ∀ t : Γ(A,⊤), AlgebraicGeometry.IdealSheafData.stalk (zeroScheme X A t) x ≤
          IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ 2) ∧ MMP.Mori.degreeOn k s B.subschemeι d.le A = 1 := by
  let A := sheafDual (canonicalBundle s)
  letI := PanelG.threefoldAnticanonicalInvertible s dim
  refine fun ample rho index => ?_
  letI : IsIntegral X := v.toIsVariety.toIsIntegral
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian X := {}
  rcases nonTwoGeneratedBase_finite_or_integralCurve (d := 3) dim.le A with fin | ⟨B,hB,d,inside⟩
  · exact Or.inl fin
  · letI : IsIntegral B.subscheme := hB
    have atGeneric := inside (genericPoint B.subscheme).2
    have double := completeBase_double_along_curve_of_bad_generic s (isRegular_of_smooth_over_field s)
      dim A B d atGeneric
    exact Or.inr ⟨B,hB,d,inside,double,anticanonicalDegree_of_doubledFixedCurve s dim B d ample rho index double⟩

end FanoThreefolds.PanelE
