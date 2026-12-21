import FanoThreefolds.NativeGenusSixRecognitionTarget
import FanoThreefolds.NativeGenusBoundLineSquare
import FanoThreefolds.NativeGenusBoundJetRanks

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom schemePullbackClass_comp)
open Stacks.ProjectiveFromSections (GeneratesStalks exists_mem_nvCover_of_generatesStalks)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Threefold.Bridges (twistOne)

universe u
namespace FanoThreefolds.PanelE.GenusSixRecognition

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

open Stacks.Duality
open GenusBound.Products
variable {C : Scheme.{u}}

/-- On an integral curve the square has degree 4n − 8. Already at n = 3
this dominates 2g − 1, so the genus-two case is included. -/
private theorem canonical_square [IsIntegral C] (q : C ⟶ Spec (.of k)) [IsProper q]
    (dc : topologicalKrullDim C = 1)
    (L : C.Modules) [il : Stacks.Ample.IsInvertibleModule C L]
    (can : L ≅ dualizingSheafOverField q) (large : 3 ≤ n)
    (deg : invertibleCurveDegree k q dc.le L = 2*(n : ℤ)-4) :
    (genus q : ℤ) = (n : ℤ)-1 ∧ sections q (pointLineClass L) = (n : ℤ)-1 ∧
      sections q ((2 : ℤ) • pointLineClass L) = 3*(n : ℤ)-6 := by
  letI : IsCurve k q := { toIsIntegral := inferInstance, topologicalKrullDim_eq_one := dc }
  letI := fixedConstants_iso q (recognitionConstantRank q)
  let W := dualizingSheafOverField q
  letI iL : Stacks.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ il
  letI iw : Stacks.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 W :=
    Stacks.SheafOfModules.isInvertible_of_iso _ _ can
  letI : Stacks.Ample.IsInvertibleModule C W := iw.toAlgebraicGeometry
  have canon : invertibleCurveDegree k q dc.le L = 2 * (genus q : ℤ) - 2 :=
    (invertibleCurveDegree_eq_of_iso k q dc.le can).trans
      (invertibleCurveDegree_dualizingSheafOverField_of_isInvertible k q dc.le)
  have rank := Conic.dualizing_count q dc L can
  refine ⟨by omega,by omega,?_⟩
  let a := (2 : ℤ) • pointLineClass L
  let M := picardRep a
  letI im : Stacks.Ample.IsInvertibleModule C M := isInvertible_picardRep _
  let R := invertibleCurveDegreeHom k q dc.le
  have cm : pointLineClass M = a := picardClass_picardRep _
  have ml : R (pointLineClass L) = invertibleCurveDegree k q dc.le L :=
    invertibleCurveDegreeHom_picardClass k q dc.le L iL
  have mm : R (pointLineClass M) = invertibleCurveDegree k q dc.le M :=
    invertibleCurveDegreeHom_picardClass k q dc.le M _
  have degM : invertibleCurveDegree k q dc.le M = 4*(n : ℤ)-8 := by
    rw [← mm,cm]
    unfold a
    rw [map_zsmul R,smul_eq_mul,ml,deg]
    ring
  have van := isZero_cohomologyOverField_one_of_two_mul_genus_sub_one_le_invertibleCurveDegree
    k q M im (by rw [degM]; omega)
  letI := ModuleCat.subsingleton_of_isZero van
  have rr := finrank_sub_finrank_eq_invertibleCurveDegree_add_genus k q dc.le M
  have dead : Module.finrank k (cohomologyOverField k q M 1) = 0 := Module.finrank_zero_of_subsingleton
  rw [dead,Nat.cast_zero,sub_zero,degM] at rr
  change (Module.finrank k (cohomologyOverField k q M 0) : ℤ) = 3*(n : ℤ)-6
  omega

set_option maxHeartbeats 550000 in
private theorem section_curve_square (s : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k s]
    [Smooth s] (dx : topologicalKrullDim X = 3)
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] [IsIntegral D.subscheme]
    (dd : topologicalKrullDim D.subscheme = 2)
    (C : D.subscheme.IdealSheafData) [IsEffectiveCartierDivisor C] [IsIntegral C.subscheme]
    (dc : topologicalKrullDim C.subscheme = 1) (large : 3 ≤ n) :
    letI := PanelG.threefoldAnticanonicalInvertible s dx
    letI : IsProper s := isProper_of_isProjectiveMorphism s vx.isProjective
    letI : IsProper (C.subschemeι ≫ D.subschemeι ≫ s) := properPairCutProjection s D C
    let R := schemePullbackClassHom D.subschemeι
    let A := pointLineClass (sheafDual (canonicalBundle s))
    let b := picardClass D
    let t := C.subschemeι ≫ D.subschemeι ≫ s
    let L := schemePullbackClassHom C.subschemeι (R b)
    picardClass C = R A →
    picardIntersection k s (𝟙 X) 3 dx.le ![A,b,b] = 2*(n : ℤ)-4 →
      (genus t : ℤ) = (n : ℤ)-1 ∧ sections t L = (n : ℤ)-1 ∧
        sections t ((2 : ℤ) • L) = 3*(n : ℤ)-6 := by
  intro R A b t L cls mixed
  let q := D.subschemeι ≫ s
  letI : IsProper s := isProper_of_isProjectiveMorphism s vx.isProjective
  letI : IsProper q := properCutProjection s D
  letI : IsProper t := properPairCutProjection s D C
  let T := (Scheme.Modules.pullback D.subschemeι).obj (divisorSheaf D)
  let P := (Scheme.Modules.pullback C.subschemeι).obj T
  letI : Stacks.Ample.IsInvertibleModule X (divisorSheaf D) := Stacks.Divisors.isInvertible_divisorSheaf D
  letI iT : Stacks.Ample.IsInvertibleModule D.subscheme T :=
    isInvertible_pullbackObj D.subschemeι (divisorSheaf D)
  letI : Stacks.Ample.IsInvertibleModule C.subscheme P := isInvertible_pullbackObj C.subschemeι T
  have ht : R b = pointLineClass T :=
    DelPezzo.CubicPicard.pullbackClass_of_iso D.subschemeι (divisorSheaf D) T _ _ (Iso.refl _)
  have hp : schemePullbackClassHom C.subschemeι (pointLineClass T) = pointLineClass P :=
    DelPezzo.CubicPicard.pullbackClass_of_iso C.subschemeι T P _ _ (Iso.refl _)
  have line : L = pointLineClass P := (congrArg (schemePullbackClassHom C.subschemeι) ht).trans hp
  have pr : picardIntersection k s (𝟙 X) 3 dx.le ![A,b,b] =
      surfacePicardForm q dd.le (R b) (R A) :=
    (rotate_product s dx A b b).trans
      (Conic.integral_cartier_pair s dx D.subschemeι dd D D.ker_subschemeι b A)
  have degree : surfacePicardForm q dd.le (pointLineClass T) (picardClass C) =
      invertibleCurveDegree k t dc.le P := Conic.surface_pair_degree q dd C dc.le T (n := iT)
  rw [← ht,cls] at degree
  obtain ⟨can⟩ := Conic.mixed_dualizing s dx D C cls
  rw [line]
  exact canonical_square t dc P can.symm large (degree.symm.trans (pr.symm.trans mixed))

private theorem paired_cut_bound [IsIntegral X] (s : X ⟶ Spec (.of k)) [IsProper s]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] [IsIntegral D.subscheme]
    (C : D.subscheme.IdealSheafData) [IsEffectiveCartierDivisor C]
    (B : X.picardGroup) (hD : picardClass D = B)
    (hc : picardClass C = schemePullbackClassHom D.subschemeι B)
  :
    let R := schemePullbackClassHom D.subschemeι
    let S := schemePullbackClassHom C.subschemeι
    let t := C.subschemeι ≫ D.subschemeι ≫ s
    sections t (S (R B)) = 2 → sections t ((2 : ℤ) • S (R B)) = 3 →
    sections s B ≤ 4 ∧ sections s ((2 : ℤ) • B) ≤ 10 := by
  intro R S t rank1 rank2
  let q := D.subschemeι ≫ s
  letI : IsProper q := properCutProjection s D
  have main := subtract_cartier s D B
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
  have cost : sections t (S (R ((2 : ℤ) • B))) = 3 :=
    (congrArg (sections t) ((congrArg S (map_zsmul R (2 : ℤ) B)).trans
      (map_zsmul S (2 : ℤ) (R B)))).trans rank2
  have cut : R ((2 : ℤ) • B) - R B = R B :=
    (map_sub R ((2 : ℤ) • B) B).symm.trans (congrArg R (twice B))
  rw [hc,cut,cost] at middle
  rw [hD,twice B] at first
  change sections s B ≤ sections s (B - picardClass D) + sections q (R B) at main
  rw [hD,sub_self,Conic.constant_sections] at main
  omega

set_option maxHeartbeats 950000 in
/-- The square of the generated anticanonical system of the point blowup
has at most ten sections. A prime member and an integral curve suffice. -/
theorem square_upper (s : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k s] [Smooth s]
    [IsProper s] (dx : topologicalKrullDim X = 3)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsProper j]
    (tri : j ≫ projToSpecCoeff k n = s)
    (pol : (Scheme.Modules.pullback j).obj (twistOne k n) ≅ sheafDual (canonicalBundle s)) :
    letI := PanelG.threefoldAnticanonicalInvertible s dx
    let A := pointLineClass (sheafDual (canonicalBundle s))
    GenusBound.Line.PrimeMember X A →
    picardIntersection k s (𝟙 X) 3 dx.le ![A,A,A] = 2 → sections s A ≤ 4 ∧ sections s ((2 : ℤ) • A) ≤ 10 := by
  letI := PanelG.threefoldAnticanonicalInvertible s dx
  intro A mem vol
  letI : IsIntegral X := vx.toIsVariety.toIsIntegral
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
    exact (by decide : (2 : ℤ) ≠ 0) (vol.symm.trans (cut.trans zero))
  obtain ⟨C,eff,ic,dc,cl⟩ := Conic.integral_surface_cut q dd g face image
  letI := eff
  letI := ic
  have cc : picardClass C = R A := cl.trans eq
  have mixed : picardIntersection k s (𝟙 X) 3 dx.le ![A,picardClass D,picardClass D] =
      2*(3 : ℤ)-4 := by rw [ord,vol]; decide
  obtain ⟨_,one,two⟩ := section_curve_square (n := 3) s dx D dd C dc
    (by decide) cc mixed
  rw [ord] at one two
  exact paired_cut_bound s D C A ord cc (one.trans (by decide)) (two.trans (by decide))

end FanoThreefolds.PanelE.GenusSixRecognition
