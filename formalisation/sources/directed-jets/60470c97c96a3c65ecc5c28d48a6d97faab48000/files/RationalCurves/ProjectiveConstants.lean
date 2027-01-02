import RationalCurves.ProjectiveFractions
import MiyaokaMori.AlgebraicGeometry.Proj.ProjectiveSpace.ProjectiveSpaceChartPolynomial
import MiyaokaMori.AlgebraicGeometry.Proj.ProjectiveSpace.ProjectiveSpaceStructureMorphism

/-! The actual base-ring map on a projective chart. The computation of
the structural morphism from degree zero adapts the opening calculation in
MiyaokaMori.AlgebraicGeometry.Proj.Twist.RelativeProjEvaluationScalar
(Apache-2.0) to polynomial Proj. No relative-Proj evaluation results are needed. -/

open AlgebraicGeometry CategoryTheory MvPolynomial Opposite
universe u
namespace RationalCurves.Projective
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

abbrev base (K : Type u) [Field K] := Spec (CommRingCat.of K)
abbrev proj (K : Type u) [Field K] (N : ℕ) := ProjectiveSpace N K ↘ base K

variable {K : Type u} [Field K] {N : ℕ}

def fromDegreeZero (K : Type u) [Field K] (N : ℕ) :
    CommRingCat.of (grading K N 0) ⟶ Γ(ProjectiveSpace N K,⊤) :=
  CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (grading K N) (Submonoid.powers 1)) ≫
    Proj.awayToSection (grading K N) 1 ≫
    (ProjectiveSpace N K).presheaf.map (homOfLE (Proj.basicOpen_one (grading K N)).symm.le).op

theorem fromDegreeZero_spec (K : Type u) [Field K] (N : ℕ) :
    Proj.toSpecZero (grading K N) = (ProjectiveSpace N K).toSpecΓ ≫
      Spec.map (fromDegreeZero K N) := by
  unfold Proj.toSpecZero Proj.basicOpenToSpec fromDegreeZero
  rw [Spec.map_comp, Spec.map_comp, Scheme.isoOfEq_inv]
  have h := Scheme.Opens.toSpecΓ_SpecMap_presheaf_map (X := Proj (grading K N)) ⊤
    (Proj.basicOpen (grading K N) 1) (Proj.basicOpen_one (grading K N)).symm.le
  rw [Scheme.Opens.toSpecΓ_top] at h
  have h' := reassoc_of% h
  simp only [Category.assoc]
  rw [← h', ← Category.assoc (Proj (grading K N)).topIso.inv, Scheme.toIso_inv_ι,
    Category.id_comp]
  rfl

theorem fromDegreeZero_val (c : grading K N 0) (x : (⊤ : (ProjectiveSpace N K).Opens)) :
    ((fromDegreeZero K N c).1 x).val = Localization.mk c.val 1 := by
  unfold fromDegreeZero
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply]
  erw [Proj.res_apply, ProjectiveSpectrum.Proj.awayToSection_apply]
  change IsLocalization.map _ (RingHom.id (Coord K N)) _ (Localization.mk c.val 1) = _
  rw [Localization.mk_eq_mk', IsLocalization.map_mk', Localization.mk_eq_mk']
  rfl

theorem base_pullback (N : ℕ) (c : K) :
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (proj K N).appTop).hom c =
      fromDegreeZero K N (algebraMap K (grading K N 0) c) := by
  have hp : proj K N = Proj.toSpecZero (grading K N) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (grading K N 0))) := rfl
  rw [hp, Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
    Category.assoc, CommRingCat.hom_comp, RingHom.comp_apply]
  have h (a : grading K N 0) : (Proj.toSpecZero (grading K N)).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (grading K N 0))).inv a) = fromDegreeZero K N a := by
    erw [fromDegreeZero_spec, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop,
      Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply, Iso.inv_hom_id_apply]
    rfl
  exact h _

abbrev scalars (A : (ProjectiveSpace N K).Opens) :=
  ((proj K N).appLE ⊤ A (show A ≤ (proj K N) ⁻¹ᵁ ⊤ from le_top)).hom

theorem eval_constant {A : (ProjectiveSpace N K).Opens}
    (h : originPrime K N ∈ A) (c : K) :
    atPrime h (scalars A ((Scheme.ΓSpecIso (CommRingCat.of K)).inv c)) =
      fraction K N (C c) := by
  have e : primeValue h (scalars A ((Scheme.ΓSpecIso (CommRingCat.of K)).inv c)) =
      algebraMap (Coord K N) (Localization (⊥ : Ideal (Coord K N)).primeCompl) (C c) := by
    change (((((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
      (proj K N).appTop).hom c)).1 ⟨originPrime K N,trivial⟩).val = _
    rw [base_pullback, fromDegreeZero_val, Localization.mk_one_eq_algebraMap]
    rfl
  rw [atPrime, RingHom.comp_apply, e, IsLocalization.lift_eq]

def chartMap (K : Type u) [Field K] {N : ℕ} (i : Fin (N+1)) :
    MvPolynomial {j : Fin (N+1) // j ≠ i} K →+* Γ(ProjectiveSpace N K,D K i) :=
  (Proj.awayToSection (grading K N) (X i)).hom.comp (ProjectiveSpace.polyToChart N K i)

theorem chartMap_surj (K : Type u) [Field K] {N : ℕ} (i : Fin (N+1)) :
    Function.Surjective (chartMap K i) := by
  intro s
  let a := Proj.basicOpenIsoAway (grading K N) (X i) (isHomogeneous_X K i) Nat.one_pos
  refine ⟨ProjectiveSpace.chartToPoly N K i (a.inv s), ?_⟩
  have he := DFunLike.congr_fun (ProjectiveSpace.polyToChart_comp_chartToPoly N K i) (a.inv s)
  rw [RingHom.comp_apply, RingHom.id_apply] at he
  exact (congrArg (fun x => a.hom x) he).trans (a.inv_hom_id_apply s)

theorem chartMap_variable (K : Type u) [Field K] {N : ℕ} (i : Fin (N+1))
    (j : {j : Fin (N+1) // j ≠ i}) :
    chartMap K i (X j) = ratio K i j.val := by
  exact congrArg (fun x => (Proj.awayToSection (grading K N) (X i)).hom x)
    (ProjectiveSpace.polyToChart_X N K i j)

theorem chartMap_constant (i : Fin (N+1)) (c : K) :
    chartMap K i (C c) = scalars (D K i) ((Scheme.ΓSpecIso (CommRingCat.of K)).inv c) := by
  apply atPrime_injective K i
  have hm : chartMap K i (C c) = divided i (C c) (isHomogeneous_C _ c) := by
    have h := (ProjectiveSpace.polyToChart_C N K i c).trans
      (ProjectiveSpace.algebraMap_zero_eq_mk N K i _)
    exact congrArg (fun x => (Proj.awayToSection (grading K N) (X i)).hom x) h
  rw [eval_constant, hm, atPrime_divided, pow_zero, div_one]

end
end RationalCurves.Projective
