import FanoThreefolds.NativeGenusBoundFiniteSeparation
import FanoThreefolds.NativeGenusBoundLineFibre
import FanoThreefolds.NativeGenusBoundPlaneLines
import FanoThreefolds.NativeGenusBoundPlaneTests

/-! The restriction of the complete point projection to its exceptional plane. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.ProjectiveFromSections (GeneratesStalks)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance planeImmersionTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {m n : ℕ}

/-- The residual polarization restricts to the degree-two twist on the
actual polynomial plane, including its structure map to the ground field. -/
theorem exceptional_restriction (s : Y ⟶ Spec (.of k)) [Smooth s] [SmoothOfRelativeDimension 3 s]
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _)
    (H : Y.Modules) [invH : Stacks.Ample.IsInvertibleModule Y H]
    (A : (blowUp p.ker).Modules) [invA : Stacks.Ample.IsInvertibleModule _ A]
    (e : A ⊗ divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
      (Scheme.Modules.pullback (blowUpToBase p.ker)).obj H) :
    ∃ u : AlgebraicGeometry.Proj (polyGrading k 2) ≅ (exceptionalIdeal p.ker).subscheme,
      let i := u.hom ≫ (exceptionalIdeal p.ker).subschemeι
      i ≫ blowUpToBase p.ker ≫ s = projToSpecCoeff k 2 ∧
      Nonempty ((Scheme.Modules.pullback i).obj A ≅ planeTwistModule k 2) := by
  let P := AlgebraicGeometry.Proj (polyGrading k 2)
  let E := exceptionalIdeal p.ker
  let f := blowUpToBase p.ker
  letI eff : IsEffectiveCartierDivisor E := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal p.ker
  obtain ⟨u,w,⟨twist⟩⟩ := exceptional_plane s p hp
  let i := u.hom ≫ E.subschemeι
  have tri : i ≫ f = projToSpecCoeff k 2 ≫ p := (Category.assoc _ _ _).trans w
  have face : i ≫ f ≫ s = projToSpecCoeff k 2 := by
    rw [← Category.assoc,tri,Category.assoc,hp,Category.comp_id]
  obtain ⟨triv,neg⟩ := plane_classes p i tri twist (Y.picardClass H invH)
  let N := (Scheme.Modules.pullback i).obj A
  letI := isInvertible_pullbackObj i A
  have eq := DelPezzo.CubicPicard.pullbackClass_of_iso i A N invA inferInstance (Iso.refl _)
  have two : planeTwistClass k 2 = (2 : ℤ) • planeTwistClass k 1 := by
    have h := map_zsmul (Stacks.PicardUFD.twistPicardHom k 2) (2 : ℤ) (1 : ℤ)
    rw [smul_eq_mul,mul_one] at h
    exact h
  refine ⟨u,face,(P.picardClass_eq_iff N (planeTwistModule k 2) inferInstance (planeTwistInv k 2)).mp ?_⟩
  exact eq.symm.trans (by
    rw [residual_class f E H A e,map_sub,map_zsmul,triv,neg,smul_neg,zero_sub,neg_neg]
    exact two.symm)

variable [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 700000 in
/-- The ambient system separates every length-two test on the plane,
using completeness on each line. -/
theorem projection_on_plane (q : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k q] [Smooth q]
    (d : topologicalKrullDim X = 3)
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (anti : A ≅ sheafDual (canonicalBundle q))
    (gen : GeneratesStalks (id : Γ(A, ⊤) → Γ(A, ⊤)))
    (vol : selfIntersectionNumber k q (𝟙 X) 3 d.le A = 2 * (n : ℤ))
    (rank : n + 3 ≤ Module.finrank k (globalSectionsOverField k q A))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k (m+6))) [IsProper j]
    (tr : j ≫ projToSpecCoeff k (m+6) = q) (pol : PanelG.RegularCut.cutTwist j 1 ≅ A)
    (full : Function.Bijective (pullbackSectionTop j (twistingSheaf (polyGrading k (m+6)) 1)))
    (dim : topologicalKrullDim j.image = 3) (bir : IsBirational j.toImage)
    (nd : NoSurfaceDrop j) (small : SmallFactorization q j)
    (i : AlgebraicGeometry.Proj (polyGrading k 2) ⟶ X) [IsClosedImmersion i]
    (tri : i ≫ q = projToSpecCoeff k 2)
    (twist : (Scheme.Modules.pullback i).obj A ≅ planeTwistModule k 2) :
    IsClosedImmersion (i ≫ j) := by
  let P := AlgebraicGeometry.Proj (polyGrading k 2)
  let r := projToSpecCoeff k (m+6)
  let L : (AlgebraicGeometry.Proj (polyGrading k (m+6))).Modules :=
    twistingSheaf (polyGrading k (m+6)) 1
  letI : Stacks.Ample.IsInvertibleModule _ L := PanelG.RegularCut.cutBaseInvertible k (m+6) 1
  letI : IsProper r := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k (m+6)
  letI : IsIntegral X := vx.toIsVariety.toIsIntegral
  letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
  apply plane_immersion q i A j r tr L pol full.2
  intro T a cl len
  refine plane_tests q i A (planeTwistModule k 1) (plane_linear_rank q i tri) ?_ a len
  intro v nz
  let D := zeroScheme P (planeTwistModule k 1) v
  let b := D.subschemeι ≫ i
  letI : IsClosedImmersion b := inferInstanceAs (IsClosedImmersion (D.subschemeι ≫ i))
  obtain ⟨intD,dc,z,two⟩ := exceptional_line q i tri A twist v nz
  refine ⟨intD,dc,z,two,?_⟩
  letI : IsIntegral D.subscheme := intD
  have pos : 0 < MMP.Mori.degreeOn k q b dc.le A :=
    lt_of_lt_of_eq (by decide : (0 : ℤ) < 2) two.symm
  obtain ⟨x,cx,fin⟩ := exists_finite_on_curve q d r j tr dim nd L A pol b dc pos
  apply line_surjective q A gen b dc.le z two x cx
  intro F size hx
  have size' : IsZeroDimensionalOfDegree ((F.subschemeι ≫ b) ≫ q) 2 := by
    rw [Category.assoc]
    exact size
  exact separates_finite_fibre (m := m+5) q d A anti vol rank j (by omega) tr pol full.1
    bir small (F.subschemeι ≫ b) size' ⟨x,hx⟩ fin

end FanoThreefolds.PanelE.GenusBound.Point
