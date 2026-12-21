import FanoThreefolds.NativeFamilyCertificatesBranches
import FanoThreefolds.NativeRankOneExhaustionProof

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open FanoThreefolds.PanelF.API20261208
open FanoThreefolds.PanelF.Claude20261208
open FanoThreefolds.PanelF.ConnectedFamilies
open FanoThreefolds.PanelF.RankOneExhaustion

universe u
namespace FanoThreefolds.PanelF.FamilyCertificates

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

variable {k : Type u} [Field k]

set_option maxHeartbeats 1800000 in
private theorem fromIndexTwo (X : SchemeOverField k) [IsProjectiveVariety k X.map]
    [Smooth X.map] (dim : topologicalKrullDim X.obj = 3)
    (H : X.obj.Modules) [Stacks.Ample.IsInvertibleModule X.obj H]
    (models : IndexTwoModels X.map dim H) :
    ∃ a ∈ rankOneKeys, SuppliedAt k a X := by
  rcases models with ⟨_, one⟩ | ⟨_, two⟩ | ⟨_, three⟩ | ⟨_, four⟩ | ⟨_, five⟩
  · obtain ⟨F, adm, e, comm, _⟩ := one
    refine ⟨(2, 1), by decide, ?_⟩
    change DegreeOne X
    exact ⟨F, adm, e, comm⟩
  · obtain ⟨π, complete, F, nz, smooth, _, _, e, he⟩ := two
    refine ⟨(2, 2), by decide, ?_⟩
    change DegreeTwo X
    refine ⟨F, nz, smooth, e, ?_⟩
    change e.hom ≫ quarticDoubleProjection F ≫ projToSpecCoeff k 3 = X.map
    rw [← Category.assoc, he, complete.1]
  · obtain ⟨j, hj, base, _, F, nz, ker⟩ := three
    refine ⟨(2, 3), by decide, ?_⟩
    change DegreeThree X
    exact ⟨F, nz, j, hj, base, ker, inferInstance⟩
  · obtain ⟨j, hj, base, _, _, Q, R, reg, ker⟩ := four
    refine ⟨(2, 4), by decide, ?_⟩
    change DegreeFour X
    exact ⟨Q, R, reg, j, hj, base, ker, inferInstance⟩
  · obtain ⟨j, hj, base, _, L, ind, ker⟩ := five
    refine ⟨(2, 5), by decide, ?_⟩
    change DegreeFive X
    exact ⟨L, ind, ⟨j, hj, base, ker, inferInstance⟩, dim⟩

set_option maxHeartbeats 1600000 in
/-- For a double quadric use the actual image of the anticanonical map,
including its given branch section and algebra. -/
private theorem fromThree (X : SchemeOverField k) [Smooth X.map]
    (model : PanelE.LowGenus.GenusThreePresentation X.map) : GenusThree X := by
  obtain ⟨j, _, polar, quartic | cover⟩ := model
  · obtain ⟨hj, F, nz, ker⟩ := quartic
    exact Or.inl ⟨⟨j, F, hj, nz, ker, polar.1⟩, inferInstance⟩
  · obtain ⟨Q, nz, ker, smooth, _, _, π, finite, _, factor, _, _, flat,
      b, bnz, branch, algebra, _⟩ := cover
    exact Or.inr ⟨j.ker.subscheme, j.ker.subschemeι, Q, b, π, inferInstance, nz,
      j.ker.ker_subschemeι.trans ker, smooth, bnz, branch, finite, flat, algebra,
      by rw [← Category.assoc, factor, polar.1]⟩

set_option maxHeartbeats 3600000 in
private theorem fromIndexOne (X : SchemeOverField k) [Smooth X.map]
    (dim : topologicalKrullDim X.obj = 3) {g : ℤ}
    (pres : PanelE.IndexOneRecognition.Presentation X.map g) :
    ∃ a ∈ rankOneKeys, SuppliedAt k a X := by
  rcases pres with ⟨_, g2⟩ | ⟨_, g3⟩ | ⟨_, g4⟩ | ⟨_, g5⟩ | ⟨_, g6⟩ |
    ⟨_, g7⟩ | ⟨_, g8⟩ | ⟨_, g9⟩ | ⟨_, g10⟩ | ⟨_, g12⟩
  · obtain ⟨_, _, π, complete, F, nz, smooth, _, _, e, he⟩ := g2
    refine ⟨(1, 2), by decide, ?_⟩
    change GenusTwo X
    refine ⟨F, nz, smooth, e, ?_⟩
    change e.hom ≫ PanelE.sexticDoubleProjection F ≫ projToSpecCoeff k 3 = X.map
    rw [← Category.assoc, he, complete.1]
  · exact ⟨(1, 4), by decide, fromThree X g3⟩
  · obtain ⟨j, hj, polar, Q, F, reg, ker⟩ := g4
    refine ⟨(1, 6), by decide, ?_⟩
    change GenusFour X
    exact ⟨Q, F, reg, j, hj, polar.1, ker, inferInstance⟩
  · obtain ⟨j, hj, polar, Q, R, T, reg, ker⟩ := g5
    refine ⟨(1, 8), by decide, ?_⟩
    change GenusFive X
    exact ⟨Q, R, T, reg, j, hj, polar.1, ker, inferInstance⟩
  · -- Restriction to the actual seven-plane works in both vertex positions.
    obtain ⟨_, _, j, L, F, _, _, ind, _, _, hj, base, ker, _⟩ := g6
    refine ⟨(1, 10), by decide, ?_⟩
    change GenusSix X
    exact ⟨j, L, PanelE.GenusSix.restrictQuadric L F, hj, ind, base, ker, inferInstance, dim⟩
  · obtain ⟨_, _, j, L, _, _, ind, _, _, hj, base, ker, _⟩ := g7
    refine ⟨(1, 12), by decide, ?_⟩
    change GenusSeven X
    exact ⟨L, ind, ⟨j, hj, base, ker, inferInstance⟩, dim⟩
  · obtain ⟨_, _, j, L, _, _, ind, _, _, hj, base, ker, _⟩ := g8
    refine ⟨(1, 14), by decide, ?_⟩
    change GenusEight X
    exact ⟨L, ind, ⟨j, hj, base, ker, inferInstance⟩, dim⟩
  · obtain ⟨_, _, j, L, _, _, ind, _, _, hj, base, ker, _⟩ := g9
    refine ⟨(1, 16), by decide, ?_⟩
    change GenusNine X
    exact ⟨L, ind, ⟨j, hj, base, ker, inferInstance⟩, dim⟩
  · obtain ⟨_, _, j, L, _, _, ind, _, _, hj, base, ker, _⟩ := g10
    refine ⟨(1, 18), by decide, ?_⟩
    change GenusTen X
    exact ⟨L, ind, ⟨j, hj, base, ker, inferInstance⟩, dim⟩
  · -- Keep the net obtained for X, without choosing a common reference net.
    obtain ⟨B, _, _, j, _, _, adm, _, _, _, _, _, _, hj, base, ker, _⟩ := g12
    refine ⟨(1, 22), by decide, ?_⟩
    change GenusTwelve X
    exact ⟨B, adm, ⟨j, hj, base, ker, inferInstance⟩, dim⟩

set_option maxHeartbeats 2400000 in
/-- Extraction on the very same scheme over k. The polarized presentation
and its generator are supplied by intrinsic exhaustion. -/
theorem recognized [IsAlgClosed k] [CharZero k] (X : SchemeOverField k) (h : Intrinsic X) :
    ∃ a ∈ rankOneKeys, SuppliedAt k a X := by
  obtain ⟨⟨v, sm, dim, ample⟩, ⟨_, rho⟩⟩ := h
  let _ : IsProjectiveVariety k X.map := v
  let _ : Smooth X.map := sm
  obtain ⟨_, _, _, _, H, hH, _, _, _, model⟩ :=
    rankOneExhaustionStatement_proved k X.obj X.map dim ample rho
  let _ : Stacks.Ample.IsInvertibleModule X.obj H := hH.toAlgebraicGeometry
  rcases model with ⟨_, space⟩ | ⟨_, quadric⟩ | ⟨_, _, two⟩ | ⟨_, _, one⟩
  · obtain ⟨e, comm, _⟩ := space
    refine ⟨(4, 1), by decide, ?_⟩
    change ProjectiveModel X
    exact ⟨e, comm⟩
  · obtain ⟨Q, nz, _, e, comm, _⟩ := quadric
    let D := PanelG.quadricThreefoldIdeal k Q
    refine ⟨(3, 2), by decide, ?_⟩
    change QuadricModel X
    exact ⟨Q, nz, e.hom ≫ D.subschemeι, inferInstance, (Category.assoc _ _ _).trans comm,
      (Scheme.Hom.ker_comp_of_isIso e.hom D.subschemeι).trans D.ker_subschemeι, sm⟩
  · exact fromIndexTwo X dim H two
  · obtain ⟨_, _, _, _, _, _, _, _, pres⟩ := one
    exact fromIndexOne X dim pres

end FanoThreefolds.PanelF.FamilyCertificates
