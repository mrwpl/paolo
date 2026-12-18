import FanoThreefolds.NativeGenusNineRecognitionTarget
import FanoThreefolds.NativeGenusBoundConicMembers
import FanoThreefolds.NativeGenusBoundPointCanonical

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
@[instance_reducible] noncomputable local instance projectiveTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Scheme.{u}} {n : ℕ}

set_option maxHeartbeats 700000 in
/-- An effective prime surface with negative self-pairing against the generated
system has no mobile part. Restricting to that surface gives the sharp bound. -/
theorem rigid_prime_bound (q : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k q]
    [Smooth q] [IsProper q] (dx : topologicalKrullDim X = 3)
    (B : X.picardGroup) (mem : GenusBound.Line.PrimeMember X B)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsProper j]
    (tri : j ≫ projToSpecCoeff k n = q)
    (pol : (Scheme.Modules.pullback j).obj (twistOne k n) ≅ sheafDual (canonicalBundle q)) :
    letI := PanelG.threefoldAnticanonicalInvertible q dx
    let A := pointLineClass (sheafDual (canonicalBundle q))
    picardIntersection k q (𝟙 X) 3 dx.le ![A,B,B] < 0 → sections q B ≤ 1 := by
  letI := PanelG.threefoldAnticanonicalInvertible q dx
  letI : IsIntegral X := vx.toIsVariety.toIsIntegral
  intro A neg
  obtain ⟨D,cart,intD,dd,cls⟩ := mem
  letI := cart
  letI := intD
  subst B
  let g := D.subschemeι ≫ j
  let s := D.subschemeι ≫ q
  let R := schemePullbackClassHom D.subschemeι
  letI : IsProper s := properCutProjection q D
  have tri' : g ≫ projToSpecCoeff k n = s :=
    (Category.assoc _ _ _).trans (congrArg (D.subschemeι ≫ ·) tri)
  have cls' : schemePullbackClassHom j (pointLineClass (twistOne k n)) = A :=
    DelPezzo.CubicPicard.pullbackClass_of_iso j _ (sheafDual (canonicalBundle q)) _ _ pol
  have eq : schemePullbackClassHom g (pointLineClass (twistOne k n)) = R A :=
    (schemePullbackClass_comp D.subschemeι j (pointLineClass (twistOne k n))).symm.trans
      (congrArg R cls')
  have cut := Conic.integral_cartier_pair q dx D.subschemeι dd D D.ker_subschemeι (picardClass D) A
  have amp : Scheme.Modules.IsAmple _ (twistOne k n) :=
    (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2
      (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k n)
  have empty := Conic.negative_sections s dd (R (picardClass D)) (projToSpecCoeff k n)
    g tri' (twistOne k n) amp (by
      rw [eq]
      exact lt_of_eq_of_lt ((rotate_product q dx A (picardClass D) (picardClass D)).trans cut).symm neg)
  have h := subtract_cartier q D (picardClass D)
  rw [sub_self,Conic.constant_sections] at h
  exact h.trans (add_le_of_nonpos_right empty)

set_option maxHeartbeats 700000 in
/-- The order-three system has dimension at most one, including the case
where its sections vanish a fourth time along the exceptional divisor. -/
theorem triple_point_bound (q : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k q]
    [Smooth q] [IsProper q] (dx : topologicalKrullDim X = 3) (H E : X.picardGroup)
    (cub : ∀ a b c e m r : ℤ,
      picardIntersection k q (𝟙 X) 3 dx.le ![a • H-b • E,c • H-e • E,m • H-r • E] =
        a*c*m*16 - b*e*r)
    (drop : ∀ r : ℕ, sections q (H-(r : ℤ) • E-E) < sections q (H-(r : ℤ) • E) →
      GenusBound.Line.PrimeMember X (H-(r : ℤ) • E))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsProper j]
    (tri : j ≫ projToSpecCoeff k n = q)
    (pol : (Scheme.Modules.pullback j).obj (twistOne k n) ≅ sheafDual (canonicalBundle q))
    (nef : MMP.Mori.IsNef k q (picardRep (H-(2 : ℤ) • E))) :
    letI := PanelG.threefoldAnticanonicalInvertible q dx
    pointLineClass (sheafDual (canonicalBundle q)) = H-(2 : ℤ) • E →
    sections q (H-(3 : ℤ) • E) ≤ 1 := by
  letI := PanelG.threefoldAnticanonicalInvertible q dx
  letI : IsIntegral X := vx.toIsVariety.toIsIntegral
  intro cls
  let P := picardIntersection k q (𝟙 X) 3 dx.le
  have product (b e r : ℤ) : P ![H-b • E,H-e • E,H-r • E] = 16 - b*e*r := by
    have pin (u : ℤ) : H - u • E = (1 : ℤ) • H - u • E :=
      congrArg (· - u • E) (one_smul ℤ H).symm
    refine Eq.trans (congrArg (fun t => P ![t,H-e • E,H-r • E]) (pin b)) ?_
    refine Eq.trans (congrArg₂ (fun t u => P ![(1 : ℤ) • H-b • E,t,u]) (pin e) (pin r)) ?_
    exact (cub 1 b 1 e 1 r).trans (by ring)
  have fifth : sections q (H-(5 : ℤ) • E) ≤ 0 := by
    by_contra! eff
    have h := nef_square_effective q vx dx _ _ eff nef
    exact (by decide : ¬ (0 : ℤ) ≤ 16 - 5*2*2) (h.trans_eq (product 5 2 2))
  have fourth : sections q (H-(4 : ℤ) • E) ≤ 1 := by
    by_contra! pos
    have eq : H-(4 : ℤ) • E-E = H-(5 : ℤ) • E := by
      rw [show (5 : ℤ) = 4 + 1 by decide,add_smul,one_smul,← sub_sub]
    have prm : GenusBound.Line.PrimeMember X (H-(4 : ℤ) • E) :=
      drop 4 (by
        change sections q (H-(4 : ℤ) • E-E) < sections q (H-(4 : ℤ) • E)
        rw [eq]
        omega)
    refine (not_le.mpr pos) (rigid_prime_bound q dx _ prm j tri pol ?_)
    rw [cls]
    exact lt_of_eq_of_lt (product 2 4 4) (by decide)
  by_contra! pos
  have eq : H-(3 : ℤ) • E-E = H-(4 : ℤ) • E := by
    rw [show (4 : ℤ) = 3 + 1 by decide,add_smul,one_smul,← sub_sub]
  have prm : GenusBound.Line.PrimeMember X (H-(3 : ℤ) • E) :=
    drop 3 (by
      change sections q (H-(3 : ℤ) • E-E) < sections q (H-(3 : ℤ) • E)
      rw [eq]
      exact fourth.trans_lt pos)
  refine (not_le.mpr pos) (rigid_prime_bound q dx _ prm j tri pol ?_)
  rw [cls]
  exact lt_of_eq_of_lt (product 2 3 3) (by decide)

end FanoThreefolds.PanelE.GenusNineRecognition
