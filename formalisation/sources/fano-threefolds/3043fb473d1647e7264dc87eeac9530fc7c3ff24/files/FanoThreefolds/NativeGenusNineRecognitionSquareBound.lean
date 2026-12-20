import FanoThreefolds.NativeGenusNineRecognitionTarget
import FanoThreefolds.NativeGenusBoundLineSquare
import FanoThreefolds.NativeGenusBoundJetRanks

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom schemePullbackClass_comp)
open Stacks.ProjectiveFromSections (GeneratesStalks exists_mem_nvCover_of_generatesStalks)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Threefold.Bridges (twistOne)

universe u
namespace FanoThreefolds.PanelE.GenusNineRecognition

open GenusBound GenusBound.Flag GenusBound.Point LowGenus
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance secantTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Scheme.{u}} {n : ℕ}

open Stacks.Ample (tensorPowModule)
open DelPezzo (surfacePicardForm)

private theorem paired_cut_bound (s : X ⟶ Spec (.of k)) [IsProper s]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] [IsIntegral D.subscheme]
    (C : D.subscheme.IdealSheafData) [IsEffectiveCartierDivisor C]
    (B : X.picardGroup) (hD : picardClass D = B)
    (hc : picardClass C = schemePullbackClassHom D.subschemeι B)
    (r : sections s B = 7) :
    let R := schemePullbackClassHom D.subschemeι
    let S := schemePullbackClassHom C.subschemeι
    let t := C.subschemeι ≫ D.subschemeι ≫ s
    sections t (S (R B)) = 5 → sections t ((2 : ℤ) • S (R B)) = 12 →
    sections s ((2 : ℤ) • B) ≤ 25 := by
  intro R S t rank1 rank2
  let q := D.subschemeι ≫ s
  letI : IsProper q := properCutProjection s D
  have first := subtract_cartier s D ((2 : ℤ) • B)
  have middle := subtract_cartier q C (R ((2 : ℤ) • B))
  have small := subtract_cartier q C (R B)
  have twice (b : X.picardGroup) : (2 : ℤ) • b - b = b := by module
  change picardClass C = R B at hc
  change sections s ((2 : ℤ) • B) ≤ sections s ((2 : ℤ) • B - picardClass D) +
    sections q (R ((2 : ℤ) • B)) at first
  change sections q (R ((2 : ℤ) • B)) ≤ sections q (R ((2 : ℤ) • B) - picardClass C) +
    sections t (S (R ((2 : ℤ) • B))) at middle
  change sections q (R B) ≤ sections q (R B - picardClass C) + sections t (S (R B)) at small
  rw [hc,sub_self,Conic.constant_sections,rank1] at small
  have cost : sections t (S (R ((2 : ℤ) • B))) = 12 :=
    (congrArg (sections t) ((congrArg S (map_zsmul R (2 : ℤ) B)).trans
      (map_zsmul S (2 : ℤ) (R B)))).trans rank2
  have cut : R ((2 : ℤ) • B) - R B = R B :=
    (map_sub R ((2 : ℤ) • B) B).symm.trans (congrArg R (twice B))
  rw [hc,cut,cost] at middle
  rw [hD,twice B,r] at first
  omega

set_option maxHeartbeats 950000 in
/-- The square of the generated anticanonical system of the point blowup
has at most twenty-five sections. A prime member and an integral curve suffice. -/
theorem square_upper (s : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k s] [Smooth s]
    [IsProper s] (dx : topologicalKrullDim X = 3)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsProper j]
    (tri : j ≫ projToSpecCoeff k n = s)
    (pol : (Scheme.Modules.pullback j).obj (twistOne k n) ≅ sheafDual (canonicalBundle s)) :
    letI := PanelG.threefoldAnticanonicalInvertible s dx
    let A := pointLineClass (sheafDual (canonicalBundle s))
    GenusBound.Line.PrimeMember X A → sections s A = 7 →
    picardIntersection k s (𝟙 X) 3 dx.le ![A,A,A] = 8 → sections s ((2 : ℤ) • A) ≤ 25 := by
  letI := PanelG.threefoldAnticanonicalInvertible s dx
  intro A mem rank vol
  obtain ⟨D,cart,intD,dd,ord⟩ := mem
  letI := cart
  letI := intD
  let q := D.subschemeι ≫ s
  let g := D.subschemeι ≫ j
  let R := schemePullbackClassHom D.subschemeι
  letI : IsProper q := properCutProjection s D
  letI : IsProper g := properCutProjection j D
  have face : g ≫ projToSpecCoeff k n = q :=
    (Category.assoc D.subschemeι j _).trans (congrArg (D.subschemeι ≫ ·) tri)
  have polClass : schemePullbackClassHom j (pointLineClass (twistOne k n)) = A :=
    DelPezzo.CubicPicard.pullbackClass_of_iso j (twistOne k n)
      (sheafDual (canonicalBundle s)) _ _ pol
  have eq : schemePullbackClassHom g (pointLineClass (twistOne k n)) = R A :=
    (pull_comp D.subschemeι j _).symm.trans (congrArg R polClass)
  have image : topologicalKrullDim g.image = 2 := by
    have upper := (MMP.Mori.topologicalKrullDim_image_le (projToSpecCoeff k n) g).trans_eq dd
    refine upper.eq_or_lt.resolve_right fun small => ?_
    have zero : surfacePicardForm q dd.le (R A) (R A) = 0 := by
      rw [← eq]
      exact square_zero_of_image_small q dd _ g face (twistOne k n) small
    have cut := Conic.integral_cartier_pair s dx D.subschemeι dd D D.ker_subschemeι A A
    rw [ord] at cut
    exact (by decide : (8 : ℤ) ≠ 0) (vol.symm.trans (cut.trans zero))
  obtain ⟨C,eff,ic,dc,cl⟩ := Conic.integral_surface_cut q dd g face image
  letI := eff
  letI := ic
  have cc : picardClass C = R A := cl.trans eq
  have mixed : picardIntersection k s (𝟙 X) 3 dx.le ![A,picardClass D,picardClass D] =
      2*(6 : ℤ)-4 := by rw [ord,vol]; decide
  obtain ⟨_,one,two⟩ := GenusBound.Line.section_curve_square (n := 6) s dx D dd C dc
    (by decide) cc mixed
  rw [ord] at one two
  exact paired_cut_bound s D C A ord cc rank (one.trans (by decide)) (two.trans (by decide))

set_option maxHeartbeats 550000 in
/-- In the complete six-space this produces a net of quadratic equations. -/
theorem quadrics_of_bound (s : X ⟶ Spec (.of k)) [IsProper s]
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsProper j]
    (tri : j ≫ projToSpecCoeff k 6 = s)
    (pol : (Scheme.Modules.pullback j).obj (twistOne k 6) ≅ M)
    (bound : sections s ((2 : ℤ) • pointLineClass M) ≤ 25) :
    ∃ F : Fin 3 → polyGrading k 6 2, LinearIndependent k F ∧
      ∀ i, PanelG.RegularCut.equationIdeal (F i) ≤ j.ker := by
  rw [sections_power] at bound
  have e := PanelB.polynomialPullbackTwistPower j M pol 2
  have rank : Module.finrank k (globalSectionsOverField k (j ≫ projToSpecCoeff k 6)
      (PanelG.RegularCut.cutTwist j 2)) =
      Module.finrank k (globalSectionsOverField k s (tensorPowModule X M 2)) := by
    rw [tri]
    exact (finrank_globalSectionsOverField k s _).trans
      ((finrank_cohomologyOverField_eq_of_iso k s e 0).trans (finrank_globalSectionsOverField k s _).symm)
  have ambient : Module.finrank k (polyGrading k 6 2) = 28 := by
    change Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 7) k 2) = _
    rw [MvPolynomial.finrank_homogeneousSubmodule,Fintype.card_fin]
    decide
  obtain ⟨F,ind,each⟩ := existsIndependentEquations j 2 3 (by decide) (by
    change 3 + Module.finrank k (globalSectionsOverField k (j ≫ projToSpecCoeff k 6)
      (PanelG.RegularCut.cutTwist j 2)) ≤ _
    rw [rank,ambient]; omega)
  exact ⟨F,ind,each⟩

end FanoThreefolds.PanelE.GenusNineRecognition
