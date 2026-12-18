import FanoThreefolds.NativeGenusBoundPointCube
import FanoThreefolds.PanelEPointFiniteBase
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.HypersurfaceTwistCohomology

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf twistTensorIsoTwist)
open Stacks.ProjectiveSpace.Cohomology

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point
open Flag

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible
@[instance_reducible] noncomputable local instance triplePointTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {Y : Scheme.{u}}

theorem conic_sections (k : Type u) [Field k] :
    sections (projToSpecCoeff k 2) ((2 : ℤ) • planeTwistClass k 1) = 6 := by
  let P := AlgebraicGeometry.Proj (polyGrading k 2)
  let T : ℤ → P.Modules := twistingSheaf (polyGrading k 2)
  let e : T 1 ⊗ T 1 ≅ T 2 := twistTensorIsoTwist (polyGrading k 2)
    (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 3) k) 1 1 2 (by decide)
  have eq : planeTwistClass k 1 + planeTwistClass k 1 = planeTwistClass k 2 :=
    (Stacks.SheafOfModules.picardClass_schemeTensor P (T 1) (T 1) (planeTwistInv k 1)
      (planeTwistInv k 1)).symm.trans ((P.picardClass_eq_iff _ _ _ _).2 ⟨e⟩)
  rw [two_zsmul,eq]
  refine (sections_class (projToSpecCoeff k 2) (T 2) (planeTwistInv k 2)).trans ?_
  have rank : Module.finrank k (cohomologyOverField k (projToSpecCoeff k 2) (T 2) 0) = 6 := by
    refine (cohomologyOverFieldIsoRestrictScalarsCoeffScalar k 2 (T 2) 0).toLinearEquiv.finrank_eq.trans ?_
    change Module.finrank k (twistCohomology k 2 2 0) = _
    rw [(twistCohomologyIsoHomogeneous k 2 2 (by decide)).toLinearEquiv.finrank_eq,
      MvPolynomial.finrank_homogeneousSubmodule,Fintype.card_fin] <;> decide
  exact_mod_cast rank

/-- The tangent class restricts to twice the line on the actual exceptional plane. -/
theorem conic_restriction (p : Spec (.of k) ⟶ Y)
    (j : AlgebraicGeometry.Proj (polyGrading k 2) ⟶ blowUp p.ker)
    (tri : j ≫ blowUpToBase p.ker = projToSpecCoeff k 2 ≫ p)
    (twist : (Scheme.Modules.pullback j).obj (exceptionalIdealModule p.ker) ≅
      twistingSheaf (polyGrading k 2) 1) (a : Y.picardGroup) :
    schemePullbackClassHom j (schemePullbackClassHom (blowUpToBase p.ker) a -
      (2 : ℤ) • picardClass (exceptionalIdeal p.ker)) = (2 : ℤ) • planeTwistClass k 1 := by
  obtain ⟨triv,neg⟩ := plane_classes p j tri twist a
  rw [map_sub,map_zsmul,triv,neg,smul_neg,zero_sub,neg_neg]

theorem third_cost [IsLocallyNoetherian Y]
    (s : Y ⟶ Spec (.of k)) [IsProper s] [Smooth s] [SmoothOfRelativeDimension 3 s]
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _)
    (a : Y.picardGroup) :
    let f := blowUpToBase p.ker
    let E := picardClass (exceptionalIdeal p.ker)
    let A := schemePullbackClassHom f a - (2 : ℤ) • E
    sections (f ≫ s) A ≤ sections (f ≫ s) (A - E) + 6 := by
  let f := blowUpToBase p.ker
  let q := f ≫ s
  let E := exceptionalIdeal p.ker
  let A := schemePullbackClassHom f a - (2 : ℤ) • picardClass E
  letI : IsProper q := inferInstanceAs (IsProper (blowUpToBase p.ker ≫ s))
  obtain ⟨e,w,⟨twist⟩⟩ := exceptional_plane s p hp
  have tri : (e.hom ≫ E.subschemeι) ≫ f = projToSpecCoeff k 2 ≫ p :=
    (Category.assoc _ _ _).trans w
  have face : e.hom ≫ E.subschemeι ≫ q = projToSpecCoeff k 2 := by
    change e.hom ≫ E.subschemeι ≫ f ≫ s = _
    rw [← Category.assoc,← Category.assoc,tri,Category.assoc,hp,Category.comp_id]
  have conic : schemePullbackClassHom (e.hom ≫ E.subschemeι) A =
      (2 : ℤ) • planeTwistClass k 1 := conic_restriction p _ tri twist a
  refine (subtract_cartier q E A).trans (add_le_add le_rfl (le_of_eq ?_))
  refine (sections_iso (E.subschemeι ≫ q) e.hom (schemePullbackClassHom E.subschemeι A)).symm.trans ?_
  rw [face,pull_comp,conic,conic_sections]

set_option maxHeartbeats 500000 in
/-- Subtracting the exceptional plane once more from the tangent
system costs at most the six coefficients of a conic. -/
theorem triple_system [IsLocallyNoetherian Y]
    (s : Y ⟶ Spec (.of k)) [IsProper s] [Smooth s] [SmoothOfRelativeDimension 3 s]
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _)
    (H : Y.Modules) [hH : Stacks.Ample.IsInvertibleModule Y H]
    (A : (blowUp p.ker).Modules) [hA : Stacks.Ample.IsInvertibleModule _ A]
    (e : A ⊗ divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
      (Scheme.Modules.pullback (blowUpToBase p.ker)).obj H)
    (rank : 8 ≤ Module.finrank k (globalSectionsOverField k (blowUpToBase p.ker ≫ s) A)) :
    let f := blowUpToBase p.ker
    let E := exceptionalIdeal p.ker
    ∃ (M : (blowUp p.ker).Modules) (inv : Stacks.Ample.IsInvertibleModule _ M),
      letI := inv
      Nonempty (M ⊗ divisorSheaf (E^3) ≅ (Scheme.Modules.pullback f).obj H) ∧
      2 ≤ Module.finrank k (globalSectionsOverField k (f ≫ s) M) ∧
      (2 : ℤ) • pointLineClass M + schemePullbackClassHom f (pointLineClass H) =
        (3 : ℤ) • pointLineClass A := by
  let X := blowUp p.ker
  let f := blowUpToBase p.ker
  let E := exceptionalIdeal p.ker
  let z := picardClass E
  let B := schemePullbackClassHom f (pointLineClass H)
  let a := pointLineClass A
  let M := picardRep (a-z)
  letI inv : Stacks.Ample.IsInvertibleModule X M := isInvertible_picardRep (a-z)
  letI cart : IsEffectiveCartierDivisor E := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal p.ker
  letI : IsEffectiveCartierDivisor (E^3) := Stacks.Divisors.isEffectiveCartierDivisor_pow cart 3
  have ca : a = B - (2 : ℤ) • z := residual_class f E H A e
  have cm : pointLineClass M = a - z := picardClass_picardRep _
  refine ⟨M,inv,?_,?_,?_⟩
  · let P := (Scheme.Modules.pullback f).obj H
    letI := isInvertible_pullbackObj f H
    let D := divisorSheaf (E^3)
    let hD := Stacks.Divisors.isInvertible_invertibleSheaf_picard (E^3)
    have eq : pointLineClass M + picardClass (E^3) = pointLineClass P := by
      have cp : B = pointLineClass P := DelPezzo.CubicPicard.pullbackClass_of_iso f H P hH
        inferInstance (Iso.refl _)
      have pow : picardClass (E^3) = (3 : ℤ) • z := Stacks.Divisors.picardClass_pow E 3
      rw [cm,ca,pow,← cp]
      module
    exact (X.picardClass_eq_iff _ _ _ _).mp
      ((Stacks.SheafOfModules.picardClass_schemeTensor X M D inv hD).trans eq)
  · have cost : sections (f ≫ s) a ≤ sections (f ≫ s) (a-z) + 6 := by
      rw [ca]
      exact third_cost s p hp (pointLineClass H)
    have x : sections (f ≫ s) a = (Module.finrank k (globalSectionsOverField k (f ≫ s) A) : ℤ) :=
      sections_global (f ≫ s) A hA
    have y : sections (f ≫ s) (a-z) = (Module.finrank k (globalSectionsOverField k (f ≫ s) M) : ℤ) := by
      rw [← cm]
      exact sections_global (f ≫ s) M inv
    rw [x,y] at cost
    change 8 ≤ Module.finrank k (globalSectionsOverField k (f ≫ s) A) at rank
    change 2 ≤ Module.finrank k (globalSectionsOverField k (f ≫ s) M)
    omega
  · change (2 : ℤ) • pointLineClass M + B = (3 : ℤ) • a
    rw [cm,ca]
    module

end FanoThreefolds.PanelE.GenusBound.Point
