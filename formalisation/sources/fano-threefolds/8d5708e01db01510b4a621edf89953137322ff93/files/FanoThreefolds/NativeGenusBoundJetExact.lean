import FanoThreefolds.NativeGenusBoundPointJets

/-! Exact cost of jet conditions in the presence of vanishing. -/

open AlgebraicGeometry CategoryTheory
open Stacks.Divisors (IsEffectiveCartierDivisor picardClass)
open Stacks.Picard (schemePullbackClassHom)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.GenusBound.Point
open Flag

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

private theorem exact_cut_rank (s : X ⟶ Spec (.of k)) [IsProper s] (j : Y ⟶ X)
    [IsClosedImmersion j] (M N : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N]
    {a : M ⟶ N} {b : N ⟶ (Scheme.Modules.pushforward j).obj ((Scheme.Modules.pullback j).obj N)}
    {w : a ≫ b = 0} (seq : (ShortComplex.mk a b w).ShortExact)
    (van : Subsingleton (cohomologyOverField k s M 1)) :
    Module.finrank k (cohomologyOverField k s N 0) =
      Module.finrank k (cohomologyOverField k s M 0) +
      Module.finrank k (cohomologyOverField k (j ≫ s) ((Scheme.Modules.pullback j).obj N) 0) := by
  let C := (Scheme.Modules.pullback j).obj N
  letI : M.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k s M
  letI : N.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k s N
  letI : C.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k (j ≫ s) C
  letI := finiteDimensional_cohomologyOverField_of_isProper k s M 0
  letI := finiteDimensional_cohomologyOverField_of_isProper k s N 0
  letI : ((Scheme.Modules.pushforward j).obj C).IsCoherent :=
    Stacks.AlgebraicGeometry.ProperMapping.isCoherent_X₃_of_shortExact_modules seq
      inferInstance inferInstance
  letI := finiteDimensional_cohomologyOverField_of_isProper k s ((Scheme.Modules.pushforward j).obj C) 0
  obtain ⟨_,inj,exc,tail,_⟩ := exists_cohomologyOverField_longExactSequence k s seq
  let a₀ := (cohomologyOverFieldMap k s a 0).hom
  let b₀ := (cohomologyOverFieldMap k s b 0).hom
  have ker : LinearMap.ker b₀ = LinearMap.range a₀ := LinearMap.exact_iff.mp (exc 0)
  have rank := b₀.finrank_range_add_finrank_ker
  rw [ker,LinearMap.finrank_range_of_inj inj] at rank
  have surj : Function.Surjective b₀ := fun y => (tail 0 y).mp (van.elim _ _)
  change Module.finrank k (cohomologyOverField k s N 0) =
    Module.finrank k (cohomologyOverField k s M 0) + Module.finrank k (cohomologyOverField k (j ≫ s) C 0)
  rw [finrank_cohomologyOverField_pushforward_of_isClosedImmersion k j s C 0]
  calc
    _ = Module.finrank k (LinearMap.range b₀) + Module.finrank k (cohomologyOverField k s M 0) :=
      rank.symm
    _ = Module.finrank k (cohomologyOverField k s M 0) + Module.finrank k (LinearMap.range b₀) :=
      Nat.add_comm _ _
    _ = _ := by rw [LinearMap.range_eq_top.mpr surj,finrank_top]

theorem exact_subtract_cartier (s : X ⟶ Spec (.of k)) [IsProper s]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] (a : X.picardGroup)
    (van : Subsingleton (cohomologyOverField k s (picardRep (a - picardClass D)) 1)) :
    sections s a = sections s (a - picardClass D) +
      sections (D.subschemeι ≫ s) (schemePullbackClassHom D.subschemeι a) := by
  let M := picardRep (a - picardClass D)
  let L := Stacks.Divisors.modulesInvertibleSheaf D
  let N := Stacks.SheafOfModules.schemeTensor X M L
  letI hM : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M :=
    isInvertible_picardRep (a - picardClass D)
  let hL := Stacks.Divisors.isInvertible_invertibleSheaf_picard D
  let hN := Stacks.SheafOfModules.isInvertible_schemeTensor X M L hM hL
  letI inv : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N := hN.toAlgebraicGeometry
  have cls : X.picardClass N inv = a := by
    refine (Stacks.SheafOfModules.picardClass_schemeTensor X M L hM hL).trans ?_
    change X.picardClass M hM + picardClass D = a
    exact (congrArg (· + picardClass D) (picardClass_picardRep (a - picardClass D))).trans
      (sub_add_cancel a (picardClass D))
  obtain ⟨_,seq⟩ := Stacks.Divisors.isShortExactTwistSequence_canonicalSections D M
  have bound := exact_cut_rank s D.subschemeι M N seq van
  have left := sections_class s N inv
  have right := sections_pullback s D.subschemeι N
  rw [cls] at left right
  rw [left,right]
  change (Module.finrank k (cohomologyOverField k s N 0) : ℤ) =
    (Module.finrank k (cohomologyOverField k s M 0) : ℤ) +
    Module.finrank k (cohomologyOverField k (D.subschemeι ≫ s)
      ((Scheme.Modules.pullback D.subschemeι).obj N) 0)
  exact_mod_cast bound

theorem exact_next_point_cost [IsLocallyNoetherian Y]
    (s : Y ⟶ Spec (.of k)) [IsProper s] [Smooth s] [SmoothOfRelativeDimension 3 s]
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _)
    (a : Y.picardGroup) (r : ℕ)
    (van : Subsingleton (cohomologyOverField k (blowUpToBase p.ker ≫ s)
      (picardRep (schemePullbackClassHom (blowUpToBase p.ker) a -
        (r.succ : ℤ) • picardClass (exceptionalIdeal p.ker))) 1)) :
    let f := blowUpToBase p.ker
    let E := picardClass (exceptionalIdeal p.ker)
    let B := schemePullbackClassHom f a
    sections (f ≫ s) (B - (r : ℤ) • E) =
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
  change sections q A = sections q (schemePullbackClassHom f a - (r.succ : ℤ) • picardClass E) + _
  rw [Nat.cast_succ,add_smul,one_smul,← sub_sub]
  rw [Nat.cast_succ,add_smul,one_smul,← sub_sub] at van
  refine (exact_subtract_cartier q E A van).trans (congrArg (sections q (A - picardClass E) + ·) ?_)
  refine (sections_iso (E.subschemeι ≫ q) e.hom (schemePullbackClassHom E.subschemeι A)).symm.trans ?_
  rw [face,pull_comp,restrict,plane_polynomial_sections]

theorem exact_point_cost [IsIntegral Y] [IsNormal Y] [IsNoetherian Y]
    (s : Y ⟶ Spec (.of k)) [IsProper s] [Smooth s] [SmoothOfRelativeDimension 3 s]
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _) (nz : p.ker ≠ ⊥)
    (a : Y.picardGroup) (r : ℕ)
    (van : ∀ i : ℕ, i ≤ r → Subsingleton (cohomologyOverField k (blowUpToBase p.ker ≫ s)
      (picardRep (schemePullbackClassHom (blowUpToBase p.ker) a -
        (i : ℤ) • picardClass (exceptionalIdeal p.ker))) 1)) :
    let f := blowUpToBase p.ker
    let E := picardClass (exceptionalIdeal p.ker)
    let B := schemePullbackClassHom f a
    sections s a = sections (f ≫ s) (B - (r : ℤ) • E) + ((r+2).choose 3 : ℤ) := by
  let f := blowUpToBase p.ker
  let E := picardClass (exceptionalIdeal p.ker)
  let B := schemePullbackClassHom f a
  let q := f ≫ s
  letI : IsIso f.c := isIso_c_blowUpToBase_of_isNormal p.ker nz
  change sections s a = sections q (B - (r : ℤ) • E) + ((r+2).choose 3 : ℤ)
  induction r with
  | zero =>
    rw [Nat.cast_zero,zero_smul,sub_zero,show (0+2 : ℕ).choose 3 = 0 by decide,Nat.cast_zero,add_zero]
    exact (sections_modification s f a).symm
  | succ r ih =>
    have step : sections q (B - (r : ℤ) • E) =
        sections q (B - (r.succ : ℤ) • E) + ((r+2).choose 2 : ℤ) :=
      exact_next_point_cost s p hp a r (van _ le_rfl)
    have sum : ((r.succ+2).choose 3 : ℤ) = ((r+2).choose 2 : ℤ) + ((r+2).choose 3 : ℤ) := by
      exact_mod_cast Nat.choose_succ_succ (r+2) 2
    rw [sum,← add_assoc]
    exact (ih (fun i hi => van i (Nat.le_succ_of_le hi))).trans (congrArg (· + ((r+2).choose 3 : ℤ)) step)

end FanoThreefolds.PanelE.GenusBound.Point
