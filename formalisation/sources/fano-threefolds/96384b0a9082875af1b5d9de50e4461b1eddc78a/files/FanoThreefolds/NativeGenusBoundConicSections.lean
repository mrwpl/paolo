import FanoThreefolds.NativeGenusBoundConicBertini
import FanoThreefolds.NativeGenusBoundConicAdjunction
import FanoThreefolds.NativeGenusBoundPointProducts
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf

/-! Bound the sections of a prime divisor on a smooth threefold by a
canonical curve on that divisor. The anticanonical morphism only has
to keep the surface image two-dimensional. -/

open AlgebraicGeometry CategoryTheory
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom schemePullbackClass_comp)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Threefold.Bridges (twistOne)
open DelPezzo (surfacePicardForm surfacePicardForm_comm)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open Flag Point

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] {X S : Scheme.{u}} {n : ℕ}

theorem constant_sections [IsIntegral X] (q : X ⟶ Spec (.of k)) [IsProper q] :
    sections q 0 = 1 := by
  let M := picardRep (0 : X.picardGroup)
  have e : M ≅ SheafOfModules.unit X.ringCatSheaf :=
    ((X.picardClass_eq_zero_iff M (isInvertible_picardRep (0 : X.picardGroup))).mp (picardClass_picardRep (0 : X.picardGroup))).some
  have rank := (finrank_cohomologyOverField_eq_of_iso k q e 0).trans (recognitionConstantRank q)
  exact congrArg (fun r : ℕ => (r : ℤ)) rank

set_option maxHeartbeats 550000 in
private theorem canonical_count (s : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k s]
    [Smooth s] (dx : topologicalKrullDim X = 3)
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] (dd : topologicalKrullDim D.subscheme = 2)
    (C : D.subscheme.IdealSheafData) [IsEffectiveCartierDivisor C] [IsIntegral C.subscheme]
    (dc : topologicalKrullDim C.subscheme = 1) :
    letI := PanelG.threefoldAnticanonicalInvertible s dx
    letI : IsProper (D.subschemeι ≫ s) := properCutProjection s D
    let R := schemePullbackClassHom D.subschemeι
    picardClass C = R (pointLineClass (sheafDual (canonicalBundle s))) →
    2 * sections (C.subschemeι ≫ D.subschemeι ≫ s)
        (schemePullbackClassHom C.subschemeι (R (picardClass D))) =
      surfacePicardForm (D.subschemeι ≫ s) dd.le (R (picardClass D)) (picardClass C) + 2 := by
  intro R cls
  let q := D.subschemeι ≫ s
  let r := C.subschemeι ≫ q
  letI : IsProper q := properCutProjection s D
  letI : IsProper r := properPairCutProjection s D C
  let T := (Scheme.Modules.pullback D.subschemeι).obj (divisorSheaf D)
  let L := (Scheme.Modules.pullback C.subschemeι).obj T
  letI : Stacks.Ample.IsInvertibleModule X (divisorSheaf D) :=
    Stacks.Divisors.isInvertible_divisorSheaf D
  letI t : Stacks.Ample.IsInvertibleModule D.subscheme T :=
    isInvertible_pullbackObj D.subschemeι (divisorSheaf D)
  letI : Stacks.Ample.IsInvertibleModule C.subscheme L := isInvertible_pullbackObj C.subschemeι T
  have ht : R (picardClass D) = pointLineClass T :=
    DelPezzo.CubicPicard.pullbackClass_of_iso D.subschemeι (divisorSheaf D) T _ _ (Iso.refl _)
  have hl : schemePullbackClassHom C.subschemeι (pointLineClass T) = pointLineClass L :=
    DelPezzo.CubicPicard.pullbackClass_of_iso C.subschemeι T L _ _ (Iso.refl _)
  have degree : surfacePicardForm q dd.le (pointLineClass T) (picardClass C) =
      invertibleCurveDegree k r dc.le L := surface_pair_degree q dd C dc.le T (n := t)
  obtain ⟨can⟩ := mixed_dualizing s dx D C cls
  have rank := dualizing_count r dc L can.symm
  rw [ht,hl]
  exact rank.trans (congrArg (· + 2) degree.symm)

private theorem surface_products (q : X ⟶ Spec (.of k)) [IsProper q]
    (dx : topologicalKrullDim X = 3) (D : X.IdealSheafData)
    [IsEffectiveCartierDivisor D] [IsIntegral D.subscheme] (dd : topologicalKrullDim D.subscheme = 2)
    (A : X.picardGroup) :
    let P := picardIntersection k q (𝟙 X) 3 dx.le
    let R := schemePullbackClassHom D.subschemeι
    let B := surfacePicardForm (D.subschemeι ≫ q) dd.le
    let d := picardClass D
    P ![A,d,d] = B (R d) (R A) ∧ P ![A,A,d] = B (R A) (R A) := by
  intro P R B d
  have cut := integral_cartier_pair q dx D.subschemeι dd D D.ker_subschemeι
  exact ⟨(rotate_product q dx A d d).trans (cut d A),
    (rotate_product q dx d A A).symm.trans (cut A A)⟩

theorem surface_sections_bound [IsIntegral S] (s : S ⟶ Spec (.of k)) [IsProper s]
    (ds : topologicalKrullDim S = 2) (d : S.picardGroup)
    (C : S.IdealSheafData) [IsEffectiveCartierDivisor C]
    (g : S ⟶ AlgebraicGeometry.Proj (polyGrading k n)) (tri : g ≫ projToSpecCoeff k n = s)
    (cls : picardClass C = schemePullbackClassHom g (pointLineClass (twistOne k n)))
    (neg : surfacePicardForm s ds.le d (picardClass C) <
      surfacePicardForm s ds.le (picardClass C) (picardClass C)) :
    sections s d ≤ sections (C.subschemeι ≫ s) (schemePullbackClassHom C.subschemeι d) := by
  let T := twistOne k n
  have amp : Scheme.Modules.IsAmple _ T := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2
    (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k n)
  have small : surfacePicardForm s ds.le (d - picardClass C)
      (schemePullbackClassHom g (pointLineClass T)) < 0 := by
    rw [← cls,surfacePicardForm_comm,map_sub,surfacePicardForm_comm s ds.le (picardClass C) d]
    exact sub_neg.mpr neg
  have van := negative_sections s ds (d-picardClass C) (projToSpecCoeff k n) g tri T amp small
  refine (subtract_cartier s C d).trans ?_
  exact (add_le_add van le_rfl).trans_eq (zero_add _)

variable [CharZero k]

set_option maxHeartbeats 700000 in
/-- Count sections on the threefold by two actual Cartier cuts. -/
theorem strict_member_sections (s : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k s]
    [Smooth s] (dx : topologicalKrullDim X = 3)
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] [IsIntegral D.subscheme]
    (dd : topologicalKrullDim D.subscheme = 2)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsProper j]
    (tri : j ≫ projToSpecCoeff k n = s)
    (pol : (Scheme.Modules.pullback j).obj (twistOne k n) ≅ sheafDual (canonicalBundle s))
    (image : topologicalKrullDim (D.subschemeι ≫ j).image = 2) :
    letI : IsProper s := isProper_of_isProjectiveMorphism s vx.isProjective
    letI := PanelG.threefoldAnticanonicalInvertible s dx
    let A := pointLineClass (sheafDual (canonicalBundle s))
    let d := picardClass D
    let P := picardIntersection k s (𝟙 X) 3 dx.le
    P ![A,d,d] < P ![A,A,d] → 2 * sections s d ≤ P ![A,d,d] + 4 := by
  intro A d P small
  let q := D.subschemeι ≫ s
  let g := D.subschemeι ≫ j
  let R := schemePullbackClassHom D.subschemeι
  letI : IsIntegral X := vx.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vx.isProjective
  letI : IsProper q := properCutProjection s D
  letI : IsProper g := properCutProjection j D
  letI := PanelG.threefoldAnticanonicalInvertible s dx
  have overBase : g ≫ projToSpecCoeff k n = q :=
    (Category.assoc D.subschemeι j (projToSpecCoeff k n)).trans (congrArg (D.subschemeι ≫ ·) tri)
  obtain ⟨C,cart,ic,dc,cls⟩ := integral_surface_cut q dd g overBase image
  letI := cart
  letI := ic
  have polClass : schemePullbackClassHom j (pointLineClass (twistOne k n)) = A :=
    DelPezzo.CubicPicard.pullbackClass_of_iso j (twistOne k n)
      (sheafDual (canonicalBundle s)) _ _ pol
  have cc : picardClass C = R A := cls.trans ((schemePullbackClass_comp D.subschemeι j
    (pointLineClass (twistOne k n))).symm.trans (congrArg R polClass))
  let B := surfacePicardForm q dd.le
  obtain ⟨h₁,h₂⟩ := surface_products s dx D dd A
  have e : P ![A,d,d] = B (R d) (picardClass C) := by rw [cc]; exact h₁
  have neg : B (R d) (picardClass C) < B (picardClass C) (picardClass C) := by
    rw [cc]
    exact lt_of_eq_of_lt h₁.symm (lt_of_lt_of_eq small h₂)
  have outer : sections s d ≤ 1 + sections q (R d) := by
    have h := subtract_cartier s D (picardClass D)
    rw [sub_self,constant_sections] at h
    exact h
  have middle := surface_sections_bound q dd (R d) C g overBase cls neg
  have last := canonical_count s dx D dd C dc cc
  change 2 * sections (C.subschemeι ≫ q) (schemePullbackClassHom C.subschemeι (R d)) =
    B (R d) (picardClass C) + 2 at last
  rw [e]
  omega

end FanoThreefolds.PanelE.GenusBound.Conic
