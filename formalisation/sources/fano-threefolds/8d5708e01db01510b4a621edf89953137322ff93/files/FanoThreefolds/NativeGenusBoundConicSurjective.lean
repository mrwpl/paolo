import FanoThreefolds.NativeGenusBoundConicMaximal
import FanoThreefolds.NativeGenusBoundConicSections

/-! Strict members force full anticanonical restriction to the exceptional
surface of the conic projection. -/

open AlgebraicGeometry CategoryTheory
open Stacks.Picard (schemePullbackClassHom)
open Stacks.Divisors (IsEffectiveCartierDivisor picardClass)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Threefold.Bridges (twistOne)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open Flag Point LowGenus

attribute [local instance] recognitionDivisorInvertible MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Scheme.{u}} {m n : ℕ}

set_option maxHeartbeats 450000 in
theorem maximal_order_two (q : X ⟶ Spec (.of k)) [IsProjectiveVariety k q] [Smooth q]
    [IsProper q] (dx : topologicalKrullDim X = 3) (H E : X.picardGroup)
    (cub : Cubics q dx H E (2*(n : ℤ)+8))
    (lower : (n : ℤ)+4 ≤ sections q (H-E))
    (cost : sections q (H-E) ≤ sections q (H-(2 : ℤ) • E) + 6)
    (r : ℕ) (hr : 2 ≤ r) (keep : sections q (H-(2 : ℤ) • E) ≤ sections q (H-(r : ℤ) • E))
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] [IsIntegral D.subscheme]
    (dd : topologicalKrullDim D.subscheme = 2) (ord : picardClass D = H-(r : ℤ) • E)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsProper j]
    (tri : j ≫ projToSpecCoeff k m = q)
    (pol : (Scheme.Modules.pullback j).obj (twistOne k m) ≅ sheafDual (canonicalBundle q))
    (nd : NoSurfaceDrop j) :
    letI := PanelG.threefoldAnticanonicalInvertible q dx
    pointLineClass (sheafDual (canonicalBundle q)) = H-E →
      r = 2 ∧ sections q (H-E) = (n : ℤ)+4 ∧ sections q (H-(2 : ℤ) • E) = (n : ℤ)-2 := by
  intro cls
  letI := PanelG.threefoldAnticanonicalInvertible q dx
  let A := pointLineClass (sheafDual (canonicalBundle q))
  let P := picardIntersection k q (𝟙 X) 3 dx.le
  have large : 2 ≤ (r : ℤ) := by omega
  have up : P ![A,picardClass D,picardClass D] < P ![A,A,picardClass D] →
      2 * sections q (picardClass D) ≤ P ![A,picardClass D,picardClass D] + 4 :=
    strict_member_sections q dx D dd j tri pol (nd D.subscheme D.subschemeι dd)
  change A = H-E at cls
  rw [cls,ord] at up
  have bound := up (cub.strict_restriction r large)
  obtain ⟨two,first,second⟩ := cub.residual_equality r large (by omega)
    (cost.trans (add_le_add keep le_rfl)) bound
  rw [two] at second
  exact ⟨by omega,by omega,by omega⟩

private theorem six_sections [IsIntegral X] (q : X ⟶ Spec (.of k)) [IsProper q]
    (J : X.IdealSheafData) [IsEffectiveCartierDivisor J] (H : X.picardGroup)
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (cls : pointLineClass A = H-picardClass J)
    (data : RestrictionNumbers (J.subschemeι ≫ q) (schemePullbackClassHom J.subschemeι H)
      (schemePullbackClassHom J.subschemeι (picardClass J)))
    (first : sections q (H-picardClass J) = (n : ℤ)+4)
    (second : sections q (H-(2 : ℤ) • picardClass J) = (n : ℤ)-2) :
    sections (J.subschemeι ≫ q) (schemePullbackClassHom J.subschemeι (pointLineClass A)) = 6 ∧
      Function.Surjective (recognitionRestriction q A J.subschemeι) := by
  obtain ⟨_,_,_,_,_,high⟩ := data
  let E := picardClass J
  let R := schemePullbackClassHom J.subschemeι
  have b := subtract_cartier q J (H-E)
  change sections q (H-E) ≤ sections q (H-E-E) + sections (J.subschemeι ≫ q) (R (H-E)) at b
  change sections (J.subschemeι ≫ q) (R H - R E) ≤ 6 at high
  change sections q (H-E) = (n : ℤ)+4 at first
  change sections q (H-(2 : ℤ) • E) = (n : ℤ)-2 at second
  rw [two_zsmul,← sub_sub] at second
  have rank : sections (J.subschemeι ≫ q) (R (H-E)) = 6 := by
    rw [← map_sub R] at high
    omega
  constructor
  · rw [cls]
    exact rank
  · apply restriction_surjective q A J
    rw [cls]
    change sections q (H-E-E) + sections (J.subschemeι ≫ q) (R (H-E)) ≤ sections q (H-E)
    omega

set_option maxHeartbeats 700000 in
/-- The entire restriction consists of six sections, all lifted from
the actual anticanonical bundle on the conic blowup. -/
theorem ConicProjection.full_restriction
    (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) (v : AtVolume s dy (2*(n : ℤ)+8)) (large : 5 ≤ n)
    (I : Y.IdealSheafData) (di : topologicalKrullDim I.subscheme ≤ 1)
    (h : ConicProjection s dy I n) :
    let f := blowUpToBase I
    let q := f ≫ s
    let J := exceptionalIdeal I
    letI := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I
    letI := PanelG.threefoldAnticanonicalInvertible s dy
    let H := schemePullbackClassHom f (pointLineClass (sheafDual (canonicalBundle s)))
    let E := picardClass J
    sections q (H-E) = (n : ℤ)+4 ∧ sections q (H-(2 : ℤ) • E) = (n : ℤ)-2 ∧
      sections (J.subschemeι ≫ q) (schemePullbackClassHom J.subschemeι (H-E)) = 6 ∧
      Function.Surjective (recognitionRestriction q (sheafDual (canonicalBundle q)) J.subschemeι) := by
  intro f q J H E
  obtain ⟨r,hr,keep,D,cart,intD,dd,ord⟩ := ConicProjection.maximal_member s dy v large I di h
  have original := h
  obtain ⟨_,vx,sm,dx,cls,_,data,cub,lower,cost,_,_,m,j,hj,_,_,tri,⟨pol⟩,_⟩ := h
  letI := cart
  letI := intD
  letI := hj
  letI : IsIntegral (blowUp I) := vx.toIsVariety.toIsIntegral
  letI : IsProjectiveVariety k q := vx
  letI : Smooth q := sm
  letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
  letI : IsEffectiveCartierDivisor J := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I
  let A := sheafDual (canonicalBundle q)
  letI : Stacks.Ample.IsInvertibleModule (blowUp I) A := PanelG.threefoldAnticanonicalInvertible q dx
  let T := twistOne k (m+6)
  have amp : Scheme.Modules.IsAmple _ T := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2
    (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k (m+6))
  have nd := ConicProjection.no_surface_drop s dy v large I original
    (projToSpecCoeff k (m+6)) j tri T amp pol
  obtain ⟨_,first,second⟩ := maximal_order_two (n := n) q dx H E cub lower cost r hr keep
    D dd ord j tri pol nd cls
  change pointLineClass A = H-E at cls
  obtain ⟨rank,sur⟩ := six_sections (n := n) q J H A cls data first second
  rw [cls] at rank
  exact ⟨first,second,rank,sur⟩

end FanoThreefolds.PanelE.GenusBound.Conic
