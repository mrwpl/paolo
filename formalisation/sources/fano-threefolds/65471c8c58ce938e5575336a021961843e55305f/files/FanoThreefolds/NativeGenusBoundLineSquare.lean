import FanoThreefolds.NativeGenusBoundLineVanishing
import FanoThreefolds.NativeGenusBoundJetExact
import FanoThreefolds.NativeGenusBoundResidualRank
import StacksFrontier.AlgebraicGeometry.Curves.LargeDegreeVanishing

/-! The second graded piece for the double-line system. Mixed
adjunction gives a canonical curve of genus n−1. Only the triple-line
system contributes to the possible excess over the product bound. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Stacks.Duality
open Stacks.Picard (schemePullbackClassHom)
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)
open MMP.Threefold.Bridges (twistOne)
open DelPezzo (surfacePicardForm)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Line
open Flag Point LowGenus Products

attribute [local instance] recognitionDivisorInvertible MvPolynomial.gradedAlgebra
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance lineSquareTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y C : Scheme.{u}} {m n : ℕ}

/-- No smoothness of the integral curve is necessary. -/
theorem canonical_square [IsIntegral C] (q : C ⟶ Spec (.of k)) [IsProper q]
    (dc : topologicalKrullDim C = 1)
    (L : C.Modules) [il : Stacks.Ample.IsInvertibleModule C L]
    (can : L ≅ dualizingSheafOverField q) (large : 5 ≤ n)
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
theorem section_curve_square (s : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k s]
    [Smooth s] (dx : topologicalKrullDim X = 3)
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] [IsIntegral D.subscheme]
    (dd : topologicalKrullDim D.subscheme = 2)
    (C : D.subscheme.IdealSheafData) [IsEffectiveCartierDivisor C] [IsIntegral C.subscheme]
    (dc : topologicalKrullDim C.subscheme = 1) (large : 5 ≤ n) :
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

private theorem square_cut (q : X ⟶ Spec (.of k)) [IsProper q]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (C : D.subscheme.IdealSheafData) [IsEffectiveCartierDivisor C]
    (A E : X.picardGroup)
    (cls : picardClass C = schemePullbackClassHom D.subschemeι A)
    (rel : picardClass D = A-E)
    (van : Subsingleton (cohomologyOverField k q (picardRep (-E)) 1))
    (bd : sections (C.subschemeι ≫ D.subschemeι ≫ q)
      ((2 : ℤ) • schemePullbackClassHom C.subschemeι
        (schemePullbackClassHom D.subschemeι (picardClass D))) = 3*(n : ℤ)-6) :
    sections q ((2 : ℤ) • picardClass D) ≤ sections q (picardClass D) +
      sections q (A-(2 : ℤ) • E) + (3*(n : ℤ)-6) := by
  let R := schemePullbackClassHom D.subschemeι
  let S := schemePullbackClassHom C.subschemeι
  let B := picardClass D
  let T := (2 : ℤ) • B - A
  have first : (2 : ℤ) • B - B = B := by module
  have second : T-B = -E := by unfold T B; rw [rel]; module
  have third : T = A-(2 : ℤ) • E := by unfold T B; rw [rel]; module
  have h : Subsingleton (cohomologyOverField k q (picardRep (T-B)) 1) := by rw [second]; exact van
  have exactCut := exact_subtract_cartier q D T h
  have main := subtract_cartier q D ((2 : ℤ) • B)
  have inner := subtract_cartier (D.subschemeι ≫ q) C (R ((2 : ℤ) • B))
  have comp : R ((2 : ℤ) • B) - picardClass C = R T := by rw [cls]; exact (map_sub R _ _).symm
  have twice : S (R ((2 : ℤ) • B)) = (2 : ℤ) • S (R B) := by rw [map_zsmul R,map_zsmul S]
  change sections q T = sections q (T-B) + sections (D.subschemeι ≫ q) (R T) at exactCut
  change sections q ((2 : ℤ) • B) ≤ sections q ((2 : ℤ) • B - B) +
    sections (D.subschemeι ≫ q) (R ((2 : ℤ) • B)) at main
  change sections (D.subschemeι ≫ q) (R ((2 : ℤ) • B)) ≤
    sections (D.subschemeι ≫ q) (R ((2 : ℤ) • B)-picardClass C) +
      sections (C.subschemeι ≫ D.subschemeι ≫ q) (S (R ((2 : ℤ) • B))) at inner
  rw [first] at main
  rw [comp,twice] at inner
  change sections (C.subschemeι ≫ D.subschemeι ≫ q) ((2 : ℤ) • S (R B)) = _ at bd
  have nonneg : 0 ≤ sections q (T-B) := Int.natCast_nonneg _
  rw [← third]
  change sections q ((2 : ℤ) • B) ≤ sections q B + sections q T + _
  omega

variable [CharZero k]

set_option maxHeartbeats 650000 in
theorem quadratic_bound (s : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k s] [Smooth s]
    [IsProper s] (dx : topologicalKrullDim X = 3) (H E : X.picardGroup)
    (cub : LineCubics s dx H E (2*(n : ℤ)+8))
    (anti : letI := PanelG.threefoldAnticanonicalInvertible s dx
            pointLineClass (sheafDual (canonicalBundle s)) = H-E) (large : 5 ≤ n)
    (members : MemberBounds s H E n)
    (van : Subsingleton (cohomologyOverField k s (picardRep (-E)) 1))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsProper j]
    (tri : j ≫ projToSpecCoeff k m = s)
    (pol : (Scheme.Modules.pullback j).obj (twistOne k m) ≅ sheafDual (canonicalBundle s))
    (nd : NoSurfaceDrop j) :
    sections s ((2 : ℤ) • (H-(2 : ℤ) • E)) ≤ 4*(n : ℤ)-6 + sections s (H-(3 : ℤ) • E) := by
  obtain ⟨rank,⟨D,cart,int,dd,ord⟩,_⟩ := members
  letI := cart
  letI := int
  letI : IsProper s := isProper_of_isProjectiveMorphism s vx.isProjective
  let q := D.subschemeι ≫ s
  let g := D.subschemeι ≫ j
  let R := schemePullbackClassHom D.subschemeι
  letI : IsProper q := properCutProjection s D
  letI : IsProper g := properCutProjection j D
  letI := PanelG.threefoldAnticanonicalInvertible s dx
  have face : g ≫ projToSpecCoeff k m = q :=
    (Category.assoc D.subschemeι j _).trans (congrArg (D.subschemeι ≫ ·) tri)
  obtain ⟨C,eff,ic,dc,cl⟩ := Conic.integral_surface_cut q dd g face (nd D.subscheme D.subschemeι dd)
  letI := eff
  letI := ic
  let A := pointLineClass (sheafDual (canonicalBundle s))
  have polClass : schemePullbackClassHom j (pointLineClass (twistOne k m)) = A :=
    DelPezzo.CubicPicard.pullbackClass_of_iso j (twistOne k m)
      (sheafDual (canonicalBundle s)) _ _ pol
  have cc : picardClass C = R A := cl.trans ((pull_comp D.subschemeι j _).symm.trans (congrArg R polClass))
  change A = H-E at anti
  have mixed : picardIntersection k s (𝟙 X) 3 dx.le ![A,picardClass D,picardClass D] =
      2*(n : ℤ)-4 := by
    rw [anti,ord]
    exact (cub.residual 2).2.trans (by ring)
  have calcC := section_curve_square s dx D dd C dc large cc mixed
  have rel : picardClass D = A-E := by rw [anti,ord]; module
  have bound := square_cut (n:=n) s D C A E cc rel van calcC.2.2
  have et : A-(2 : ℤ) • E = H-(3 : ℤ) • E := by rw [anti]; module
  rw [ord,rank,et] at bound
  omega

set_option maxHeartbeats 650000 in
theorem LineProjection.quadratic_data
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) (v : AtVolume s dy (2*(n : ℤ)+8)) (large : 5 ≤ n)
    (i : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ Y) [IsClosedImmersion i]
    (tri : i ≫ s = projToSpecCoeff k 1)
    (pol : (Scheme.Modules.pullback i).obj (sheafDual (canonicalBundle s)) ≅
      twistingSheaf (polyGrading k 1) 1)
    (h : LineProjection s dy i.ker n) :
    let f := blowUpToBase i.ker
    let q := f ≫ s
    letI := PanelG.threefoldAnticanonicalInvertible s dy
    let H := schemePullbackClassHom f (pointLineClass (sheafDual (canonicalBundle s)))
    let E := picardClass (exceptionalIdeal i.ker)
    let B := H-(2 : ℤ) • E
    letI : Stacks.Ample.IsInvertibleModule _ (picardRep B) := isInvertible_picardRep _
    MemberBounds q H E n ∧ ProductIdentity (productMap q (picardRep B)) ∧
    4*(n : ℤ)-6 ≤ sections q ((2 : ℤ) • B) ∧
    sections q ((2 : ℤ) • B) ≤ 4*(n : ℤ)-6 + sections q (H-(3 : ℤ) • E) := by
  intro f q H E B
  obtain ⟨_,_,dc,_⟩ := line_centre s dy i tri pol
  have mem := LineProjection.members s dy v large i.ker dc.le h
  have van := (LineProjection.vanishing s dy v i tri pol h).2
  have original := h
  obtain ⟨nz,vx,sm,dx,cls,_,_,cub,_,_,m,j,hj,_,_,face,⟨cmp⟩,_⟩ := h
  letI := hj
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian Y := {}
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field s)
  letI : IsIntegral (blowUp i.ker) := vx.toIsVariety.toIsIntegral
  letI : IsProper f := inferInstanceAs (IsProper (blowUpToBase i.ker))
  letI : IsIso f.c := isIso_c_blowUpToBase_of_isNormal i.ker nz
  letI : IsDominant f := (isBirational_blowUpToBase i.ker nz).isDominant
  letI : Surjective f := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  letI : IsProjectiveVariety k q := vx
  letI : Smooth q := sm
  letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
  let J := exceptionalIdeal i.ker
  letI cart : IsEffectiveCartierDivisor J := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal i.ker
  letI : IsEffectiveCartierDivisor (J^2) := Stacks.Divisors.isEffectiveCartierDivisor_pow cart 2
  let L := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule Y L := PanelG.threefoldAnticanonicalInvertible s dy
  let M := picardRep B
  letI : Stacks.Ample.IsInvertibleModule (blowUp i.ker) M := isInvertible_picardRep _
  have nd := (LineProjection.no_surface_drop s dy v large i.ker original j face cmp).2
  have cap := quadratic_bound q dx H E cub cls large mem van j face cmp nd
  have cl : pointLineClass M = H-(2 : ℤ) • E := picardClass_picardRep _
  obtain ⟨e⟩ := Conic.residual_iso f J L 2 M cl
  have dim : sections q (pointLineClass M) = (n : ℤ) := (congrArg (sections q) cl).trans mem.1
  have rank := residual_rank s dy v f M (J^2) e (show 4 ≤ sections q (pointLineClass M) by omega)
  change 4 * sections q (pointLineClass M) - 6 ≤ sections q ((2 : ℤ) • pointLineClass M) at rank
  rw [dim,cl] at rank
  exact ⟨mem,residual_product_identity s dy v f M (J^2) e,rank,cap⟩

end FanoThreefolds.PanelE.GenusBound.Line
