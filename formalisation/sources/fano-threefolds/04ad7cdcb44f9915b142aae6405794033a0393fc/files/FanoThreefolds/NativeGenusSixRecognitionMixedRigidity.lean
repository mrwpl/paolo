import FanoThreefolds.NativeGenusNineRecognitionDegreeRigidity
import FanoThreefolds.NativeGenusSixExistenceNineForms

/-! A quadric followed by three hyperplanes on a degree-five sevenfold.
An integral threefold component of degree ten accounts for the whole
intersection, including its scheme structure. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE.GenusSixRecognition

open GenusNineRecognition.Slice
open PanelG.RegularCut (equationIdeal cutBaseInvertible cutTwistInvertible)
open GenusSix (coneIdeal linearIdeal sectionIdeal restrictQuadric)

attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
  cutBaseInvertible cutTwistInvertible MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- Intrinsic data of the fixed Plücker cone in projective ten-space. -/
structure ConeFacts (k : Type u) [Field k] : Prop where
  integral : IsIntegral (coneIdeal k).subscheme
  cm : IsCohenMacaulay (coneIdeal k).subscheme
  dimension : topologicalKrullDim (coneIdeal k).subscheme = 7
  degree : power (coneIdeal k).subschemeι 7 dimension.le = 5

variable {k : Type u} [Field k] {X Z : Scheme.{u}}

set_option maxHeartbeats 850000 in
theorem mixed_rigidity [IsIntegral X] (i : X ⟶ Space k 10) [IsClosedImmersion i]
    (dx : topologicalKrullDim X = 3) (mass : power i 3 dx.le = 10)
    (j : Z ⟶ Space k 10) [IsClosedImmersion j] [IsIntegral Z]
    (dz : topologicalKrullDim Z = 7) (cm : IsCohenMacaulay Z)
    (degree : power j 7 dz.le = 5)
    (L : Fin 3 → polyGrading k 10 1) (F : polyGrading k 10 2)
    (c : Component i (sumCut (j.ker ⊔ equationIdeal F) L)) :
    sumCut (j.ker ⊔ equationIdeal F) L = i.ker := by
  have proper : ¬ equationIdeal F ≤ j.ker := by
    intro inside
    rw [sup_eq_left.mpr inside] at c
    have wrong := (rigidity i dx 1 (by decide) 3 j (d := 7) dz (by decide) L c).1
    omega
  let D := stepIdeal j F
  let m := D.subschemeι ≫ j
  have ker : m.ker = j.ker ⊔ equationIdeal F := step_kernel j F
  rw [← ker] at c ⊢
  have inc : m.ker ≤ i.ker := le_sup_left.trans c.1
  letI : Nonempty D.subscheme := ⟨IsClosedImmersion.lift m i inc (genericPoint X)⟩
  obtain ⟨dd,pure,inherits,pow⟩ := cut_degree j F (d := 6) dz proper
  have md : power m 6 dd.le = 10 := by
    change power m 6 dd.le = (↑(2 : ℕ) : ℤ) * power j 7 dz.le at pow
    exact pow.trans (by rw [degree] <;> decide)
  obtain ⟨P,dp,ip,pinc,ix,_,rig⟩ := component_mass i m (d := 6) dd pure inc
  letI := ip
  have cp : Component i (sumCut P.subschemeι.ker L) := by
    refine ⟨sup_le ix (le_sup_right.trans c.1),?_⟩
    intro V t _ _ van small
    exact c.2 _ t ((sup_le_sup_right pinc _).trans van) small
  have bound := (rigidity i dx 1 (by decide) 3 P.subschemeι (d := 6) dp
    (by decide) L cp).2.1
  have full : power m 6 dd.le ≤ power P.subschemeι 6 dp.le :=
    (md.trans mass.symm).le.trans (by simpa only [Nat.cast_one,one_pow,one_mul] using bound)
  letI : IsIntegral D.subscheme := rig (inherits cm) full
  exact (rigidity i dx 1 (by decide) 3 m (d := 6) dd (by decide) L c).2.2
    (inherits cm) (by rw [md,mass] <;> decide)

/-- The literal supplied section ideal agrees with the ideal obtained
by taking the quadric first and then all three rows. -/
theorem quadric_first (L : Fin 3 → polyGrading k 10 1) (F : polyGrading k 10 2) :
    sectionIdeal L (restrictQuadric L F) =
      sumCut ((coneIdeal k).subschemeι.ker ⊔ equationIdeal F) L := by
  rw [GenusSix.Existence.sectionIdeal_eq_ambient,Scheme.IdealSheafData.ker_subschemeι]
  change coneIdeal k ⊔ (linearIdeal L ⊔ equationIdeal F) =
    (coneIdeal k ⊔ equationIdeal F) ⊔ linearIdeal L
  rw [sup_assoc,sup_comm (equationIdeal F)]

theorem section_of_component (cone : ConeFacts k) [IsIntegral X]
    (i : X ⟶ Space k 10) [IsClosedImmersion i]
    (dx : topologicalKrullDim X = 3) (mass : power i 3 dx.le = 10)
    (L : Fin 3 → polyGrading k 10 1) (F : polyGrading k 10 2)
    (c : Component i (sectionIdeal L (restrictQuadric L F))) :
    i.ker = sectionIdeal L (restrictQuadric L F) := by
  letI := cone.integral
  rw [quadric_first] at c ⊢
  exact (mixed_rigidity i dx mass (coneIdeal k).subschemeι cone.dimension cone.cm
    cone.degree L F c).symm

end FanoThreefolds.PanelE.GenusSixRecognition
