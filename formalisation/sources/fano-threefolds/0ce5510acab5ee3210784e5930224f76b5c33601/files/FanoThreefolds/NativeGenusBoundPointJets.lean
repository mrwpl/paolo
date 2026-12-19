import FanoThreefolds.NativeGenusBoundTriplePoint

/-! Cost of an arbitrary multiplicity at a smooth point, by successive
restrictions to the actual exceptional plane. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.Divisors (picardClass)
open Stacks.Picard (schemePullbackClassHom)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf twistTensorIsoTwist)
open Stacks.ProjectiveSpace.Cohomology

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point
open Flag

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible
@[instance_reducible] noncomputable local instance jetCostTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {Y : Scheme.{u}}

theorem plane_twist_multiple (k : Type u) [Field k] (r : ℕ) :
    (r : ℤ) • planeTwistClass k 1 = planeTwistClass k r := by
  let P := AlgebraicGeometry.Proj (polyGrading k 2)
  let T : ℤ → P.Modules := twistingSheaf (polyGrading k 2)
  induction r with
  | zero =>
    rw [Nat.cast_zero,zero_smul]
    exact ((P.picardClass_eq_zero_iff (T 0) (planeTwistInv k 0)).2
      ⟨Stacks.AlgebraicGeometry.ProjEulerSequence.twistingSheafZeroIsoUnit (polyGrading k 2)⟩).symm
  | succ r ih =>
    rw [Nat.cast_succ,add_smul,one_smul,ih]
    let e : T r ⊗ T 1 ≅ T ((r : ℤ) + 1) := twistTensorIsoTwist (polyGrading k 2)
      (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 3) k) r 1 _ rfl
    exact (Stacks.SheafOfModules.picardClass_schemeTensor P (T r) (T 1) (planeTwistInv k r)
      (planeTwistInv k 1)).symm.trans ((P.picardClass_eq_iff _ _ _ _).2 ⟨e⟩)

theorem plane_polynomial_sections (k : Type u) [Field k] (r : ℕ) :
    sections (projToSpecCoeff k 2) ((r : ℤ) • planeTwistClass k 1) = ((r+2).choose 2 : ℤ) := by
  let P := AlgebraicGeometry.Proj (polyGrading k 2)
  let T : P.Modules := twistingSheaf (polyGrading k 2) r
  rw [plane_twist_multiple]
  refine (sections_class (projToSpecCoeff k 2) T (planeTwistInv k r)).trans
    (congrArg (fun d : ℕ => (d : ℤ)) ?_)
  refine (cohomologyOverFieldIsoRestrictScalarsCoeffScalar k 2 T 0).toLinearEquiv.finrank_eq.trans ?_
  change Module.finrank k (twistCohomology k 2 r 0) = _
  rw [(twistCohomologyIsoHomogeneous k 2 r (by omega)).toLinearEquiv.finrank_eq,
    MvPolynomial.finrank_homogeneousSubmodule,Fintype.card_fin,Int.toNat_natCast,
    show 3 + r - 1 = r+2 by omega]
  exact Nat.choose_symm_add

theorem next_point_cost [IsLocallyNoetherian Y]
    (s : Y ⟶ Spec (.of k)) [IsProper s] [Smooth s] [SmoothOfRelativeDimension 3 s]
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _)
    (a : Y.picardGroup) (r : ℕ) :
    let f := blowUpToBase p.ker
    let E := picardClass (exceptionalIdeal p.ker)
    let B := schemePullbackClassHom f a
    sections (f ≫ s) (B - (r : ℤ) • E) ≤
      sections (f ≫ s) (B - (r.succ : ℤ) • E) + ((r+2).choose 2 : ℤ) := by
  let f := blowUpToBase p.ker
  let q := f ≫ s
  let E := exceptionalIdeal p.ker
  let A := schemePullbackClassHom f a - (r : ℤ) • picardClass E
  letI : IsProper q := inferInstanceAs (IsProper (blowUpToBase p.ker ≫ s))
  obtain ⟨e,w,⟨twist⟩⟩ := exceptional_plane s p hp
  have tri : (e.hom ≫ E.subschemeι) ≫ f = projToSpecCoeff k 2 ≫ p :=
    (Category.assoc _ _ _).trans w
  have face : e.hom ≫ E.subschemeι ≫ q = projToSpecCoeff k 2 := by
    change e.hom ≫ E.subschemeι ≫ f ≫ s = _
    rw [← Category.assoc,← Category.assoc,tri,Category.assoc,hp,Category.comp_id]
  obtain ⟨triv,neg⟩ := plane_classes p (e.hom ≫ E.subschemeι) tri twist a
  have restrict : schemePullbackClassHom (e.hom ≫ E.subschemeι) A =
      (r : ℤ) • planeTwistClass k 1 := by
    have zero : schemePullbackClassHom (e.hom ≫ E.subschemeι) (schemePullbackClassHom f a) = 0 := triv
    have minus : schemePullbackClassHom (e.hom ≫ E.subschemeι) (picardClass E) = -planeTwistClass k 1 := neg
    unfold A
    rw [map_sub,map_zsmul,zero,minus,smul_neg,zero_sub,neg_neg]
  change sections q A ≤ sections q (schemePullbackClassHom f a - (r.succ : ℤ) • picardClass E) + _
  rw [Nat.cast_succ,add_smul,one_smul,← sub_sub]
  refine (subtract_cartier q E A).trans (add_le_add le_rfl (le_of_eq ?_))
  refine (sections_iso (E.subschemeι ≫ q) e.hom (schemePullbackClassHom E.subschemeι A)).symm.trans ?_
  rw [face,pull_comp,restrict,plane_polynomial_sections]

/-- At most the number of monomials of total degree strictly below r in
three variables is lost on imposing multiplicity r at the chosen point. -/
theorem point_cost [IsIntegral Y] [IsNormal Y] [IsNoetherian Y]
    (s : Y ⟶ Spec (.of k)) [IsProper s] [Smooth s] [SmoothOfRelativeDimension 3 s]
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _) (nz : p.ker ≠ ⊥)
    (a : Y.picardGroup) (r : ℕ) :
    let f := blowUpToBase p.ker
    let E := picardClass (exceptionalIdeal p.ker)
    let B := schemePullbackClassHom f a
    sections s a ≤ sections (f ≫ s) (B - (r : ℤ) • E) + ((r+2).choose 3 : ℤ) := by
  let f := blowUpToBase p.ker
  let E := picardClass (exceptionalIdeal p.ker)
  let B := schemePullbackClassHom f a
  let q := f ≫ s
  letI : IsIso f.c := isIso_c_blowUpToBase_of_isNormal p.ker nz
  change sections s a ≤ sections q (B - (r : ℤ) • E) + ((r+2).choose 3 : ℤ)
  induction r with
  | zero =>
    rw [Nat.cast_zero,zero_smul,sub_zero,show (0+2 : ℕ).choose 3 = 0 by decide,Nat.cast_zero,add_zero]
    exact (sections_modification s f a).ge
  | succ r ih =>
    have step : sections q (B - (r : ℤ) • E) ≤
        sections q (B - (r.succ : ℤ) • E) + ((r+2).choose 2 : ℤ) := next_point_cost s p hp a r
    have sum : ((r.succ+2).choose 3 : ℤ) = ((r+2).choose 2 : ℤ) + ((r+2).choose 3 : ℤ) := by
      exact_mod_cast Nat.choose_succ_succ (r+2) 2
    rw [sum,← add_assoc]
    exact ih.trans (add_le_add step le_rfl)

end FanoThreefolds.PanelE.GenusBound.Point
