import FanoThreefolds.NativeGenusEightRecognitionTarget
import FanoThreefolds.NativeGenusBoundConicMembers
import FanoThreefolds.NativeGenusBoundPointCanonical

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom schemePullbackClass_comp)
open Stacks.ProjectiveFromSections (GeneratesStalks exists_mem_nvCover_of_generatesStalks)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Threefold.Bridges (twistOne)

universe u
namespace FanoThreefolds.PanelE.GenusEightRecognition

open GenusBound GenusBound.Flag GenusBound.Point LowGenus
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance projectiveTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Scheme.{u}} {n : ℕ}

set_option maxHeartbeats 700000 in
/-- A putative prime triple-point section has anticanonical degree two.
The anticanonical map therefore preserves its dimension. Adjunction
on its integral hyperplane cut then precludes a section. -/
theorem triple_prime_bound (q : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k q]
    [Smooth q] [IsProper q] (dx : topologicalKrullDim X = 3)
    (B : X.picardGroup) (mem : GenusBound.Line.PrimeMember X B)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsProper j]
    (tri : j ≫ projToSpecCoeff k n = q)
    (pol : (Scheme.Modules.pullback j).obj (twistOne k n) ≅ sheafDual (canonicalBundle q)) :
    letI := PanelG.threefoldAnticanonicalInvertible q dx
    let A := pointLineClass (sheafDual (canonicalBundle q))
    let P := picardIntersection k q (𝟙 X) 3 dx.le
    P ![A,A,B] = 2 → P ![A,B,B] = -4 → sections q B ≤ 0 := by
  letI := PanelG.threefoldAnticanonicalInvertible q dx
  intro A P first second
  obtain ⟨D,cart,intD,dd,cls⟩ := mem
  letI := cart
  letI := intD
  subst B
  let g := D.subschemeι ≫ j
  let s := D.subschemeι ≫ q
  let R := schemePullbackClassHom D.subschemeι
  letI : IsProper s := properCutProjection q D
  letI : IsProper g := properCutProjection j D
  have tri' : g ≫ projToSpecCoeff k n = s :=
    (Category.assoc _ _ _).trans (congrArg (D.subschemeι ≫ ·) tri)
  have cls' : schemePullbackClassHom j (pointLineClass (twistOne k n)) = A :=
    DelPezzo.CubicPicard.pullbackClass_of_iso j _ (sheafDual (canonicalBundle q)) _ _ pol
  have eq : schemePullbackClassHom g (pointLineClass (twistOne k n)) = R A :=
    (schemePullbackClass_comp D.subschemeι j (pointLineClass (twistOne k n))).symm.trans
      (congrArg R cls')
  have image : topologicalKrullDim g.image = 2 := by
    have upper := (MMP.Mori.topologicalKrullDim_image_le (projToSpecCoeff k n) g).trans_eq dd
    refine upper.eq_or_lt.resolve_right fun small => ?_
    have zero : DelPezzo.surfacePicardForm s dd.le (R A) (R A) = 0 := by
      rw [← eq]
      exact square_zero_of_image_small s dd _ g tri' (twistOne k n) small
    have cut := Conic.integral_cartier_pair q dx D.subschemeι dd D D.ker_subschemeι A A
    have two : (2 : ℤ) = 0 := first.symm.trans
      ((rotate_product q dx (picardClass D) A A).symm.trans (cut.trans zero))
    exact (by decide : (2 : ℤ) ≠ 0) two
  have bound : P ![A,picardClass D,picardClass D] < P ![A,A,picardClass D] →
      2 * sections q (picardClass D) ≤ P ![A,picardClass D,picardClass D] + 4 :=
    Conic.strict_member_sections q dx D dd j tri pol image
  have h := bound (by omega)
  omega

set_option maxHeartbeats 700000 in
/-- No triple-point section exists once the double-point system is
generated. The argument includes the possible fixed exceptional part. -/
theorem triple_point_bound (q : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k q]
    [Smooth q] [IsProper q] (dx : topologicalKrullDim X = 3) (H E : X.picardGroup)
    (cub : ∀ a b c e m r : ℤ,
      picardIntersection k q (𝟙 X) 3 dx.le ![a • H-b • E,c • H-e • E,m • H-r • E] =
        a*c*m*14 - b*e*r)
    (drop : sections q (H-(3 : ℤ) • E-E) < sections q (H-(3 : ℤ) • E) →
      GenusBound.Line.PrimeMember X (H-(3 : ℤ) • E))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsProper j]
    (tri : j ≫ projToSpecCoeff k n = q)
    (pol : (Scheme.Modules.pullback j).obj (twistOne k n) ≅ sheafDual (canonicalBundle q))
    (nef : MMP.Mori.IsNef k q (picardRep (H-(2 : ℤ) • E))) :
    letI := PanelG.threefoldAnticanonicalInvertible q dx
    pointLineClass (sheafDual (canonicalBundle q)) = H-(2 : ℤ) • E →
    sections q (H-(3 : ℤ) • E) ≤ 0 := by
  letI := PanelG.threefoldAnticanonicalInvertible q dx
  letI : IsIntegral X := vx.toIsVariety.toIsIntegral
  intro cls
  by_contra! pos
  let P := picardIntersection k q (𝟙 X) 3 dx.le
  have product (b e r : ℤ) : P ![H-b • E,H-e • E,H-r • E] = 14 - b*e*r := by
    have pin (u : ℤ) : H - u • E = (1 : ℤ) • H - u • E :=
      congrArg (· - u • E) (one_smul ℤ H).symm
    refine Eq.trans (congrArg (fun t => P ![t,H-e • E,H-r • E]) (pin b)) ?_
    refine Eq.trans (congrArg₂ (fun t u => P ![(1 : ℤ) • H-b • E,t,u]) (pin e) (pin r)) ?_
    exact (cub 1 b 1 e 1 r).trans (by ring)
  have fourth : sections q (H-(4 : ℤ) • E) ≤ 0 := by
    by_contra! eff
    have h := nef_square_effective q vx dx _ _ eff nef
    exact (by decide : ¬ (0 : ℤ) ≤ 14 - 4*2*2) (h.trans_eq (product 4 2 2))
  have eq : H-(3 : ℤ) • E-E = H-(4 : ℤ) • E := by
    rw [show (4 : ℤ) = 3 + 1 by decide,add_smul,one_smul,← sub_sub]
  have prm := drop (by rw [eq]; exact fourth.trans_lt pos)
  apply (not_le.mpr pos)
  apply triple_prime_bound q dx _ prm j tri pol
  · rw [cls]
    exact (product 2 2 3).trans (by decide)
  · rw [cls]
    exact (product 2 3 3).trans (by decide)

end FanoThreefolds.PanelE.GenusEightRecognition
