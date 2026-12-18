import FanoThreefolds.NativeSpecialFamilyComparisonCharts
import FanoThreefolds.NativeGenusSevenExistenceChartMinorPoint
import FanoThreefolds.ClaudeGenusEightExistenceUnit10

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open FanoThreefolds.PanelE.GenusSix.Existence (ConeVars coneVarsEquiv)
open FanoThreefolds.PanelE.Claude20261209.GenusEight.RChart
  (QRing jacobian std_of_jacobian smoothRel_of_appLE span_jacobian_eq_top exists_jacobian_notMem)
open FanoThreefolds.PanelE.GenusSeven.Existence (exists_chart_basicOpen_of_avoiding_primes)

universe u
namespace FanoThreefolds.PanelF.SpecialFamilyComparison.GM
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

/-- On an affine open with this presentation, each invertible Jacobian
minor supplies an open of relative dimension three in the original scheme. -/
private theorem smooth_minor {R σ : Type u} [CommRing R] [Finite σ] (count : Nat.card σ = 7)
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) (V : X.Opens) (hV : IsAffineOpen V)
    (r : Fin 4 → MvPolynomial σ R) (α : QRing r ≃+* Γ(X,V))
    (comp : (f.appLE ⊤ V le_top).hom.comp
      (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.toRingHom =
      α.toRingHom.comp (algebraMap R (QRing r))) (e : Fin 4 ↪ σ) :
    SmoothOfRelativeDimension 3 ((X.basicOpen (α (jacobian r e))).ι ≫ f) := by
  let s : Γ(X,V) := α (jacobian r e)
  let T := Γ(X,X.basicOpen s)
  haveI : IsLocalization.Away s T := hV.isLocalization_basicOpen s
  let E : Γ(X,V) ≃+* QRing r := α.symm
  have loc := IsLocalization.isLocalization_of_base_ringEquiv
    (R := Γ(X,V)) (P := QRing r) (Submonoid.powers s) T E
  letI : Algebra (QRing r) T := ((algebraMap Γ(X,V) T).comp E.symm.toRingHom).toAlgebra
  haveI : IsLocalization.Away (jacobian r e) T := by
    have pow : (Submonoid.powers s).map E = Submonoid.powers (jacobian r e) :=
      (Submonoid.map_powers _ _).trans (congrArg Submonoid.powers (α.symm_apply_apply _))
    rw [pow] at loc
    exact loc
  have std := std_of_jacobian r e T
  rw [count] at std
  let ε : R ≃+* Γ(Spec (.of R),⊤) := (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
  have factor : f.appLE ⊤ V le_top ≫ X.presheaf.map (homOfLE (X.basicOpen_le s)).op =
      f.appLE ⊤ (X.basicOpen s) le_top := Scheme.Hom.appLE_map _ _ _
  have quotientSmooth := RingHom.locally_of (R := R) (S := T)
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 3)) _ std
  have localSmooth : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 3)
      ((f.appLE ⊤ (X.basicOpen s) le_top).hom.comp ε.toRingHom) := by
    dsimp only [ε]
    rw [← factor,CommRingCat.hom_comp,RingHom.comp_assoc,comp,← RingHom.comp_assoc]
    exact quotientSmooth
  have iso := RingHom.locally_respectsIso (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 3))
  have back := iso.2 _ ε.symm localSmooth
  rw [RingHom.comp_assoc,show ε.toRingHom.comp ε.symm.toRingHom = RingHom.id _ from
    RingHom.ext ε.apply_symm_apply,RingHom.comp_id] at back
  exact smoothRel_of_appLE f (X.basicOpen s) (hV.basicOpen s) 3 back

variable {k : Type u} [Field k] [IsAlgClosed k]
    (A : Forms (LineRing k)) (h : LineRing k →+* k) (scalar : h.comp C = RingHom.id k)
    (good : Admissible (mapForms h A))
include scalar good

theorem minor_avoidance (b : Fin 10)
    (P : Ideal (relativeAlgebra A b)) (hp : P.IsPrime)
    (containsKernel : ∀ a ∈ RingHom.ker h, algebraMap (LineRing k) (relativeAlgebra A b) a ∈ P) :
    ∃ e, jacobian (relativeEquations A b) e ∉ P := by
  letI : Finite (ConeVars.{u} b) := Finite.of_equiv (Fin 7) (coneVarsEquiv b).symm
  have onto : Function.Surjective h := fun c => ⟨C c,RingHom.congr_fun scalar c⟩
  have span : Ideal.span (Set.range (jacobian
      (fun i => MvPolynomial.map h (relativeEquations A b i)))) = ⊤ := by
    rw [specialize_equations A b h scalar]
    exact span_jacobian_eq_top _ (full _ good b)
  exact @exists_jacobian_notMem (LineRing k) k (ConeVars.{u} b) _ _ 4 h onto
    (relativeEquations A b) P hp containsKernel span

theorem smooth_near (x : total A) (above : project A x = parameterPoint h (IsLocalRing.closedPoint k)) :
    ∃ V : (total A).Opens, x ∈ V ∧ SmoothOfRelativeDimension 3 (V.ι ≫ project A) := by
  obtain ⟨b,hb⟩ := chart_above A h scalar good x above
  letI : Finite (ConeVars.{u} b) := Finite.of_equiv (Fin 7) (coneVarsEquiv b).symm
  have affine : IsAffineOpen (chart A b) := isAffineOpen_subschemeChart (embed A) b.succ
  obtain ⟨e,he⟩ := exists_chart_basicOpen_of_avoiding_primes (A := LineRing k) (K := k)
    (B := relativeAlgebra A b) (X := total A) (ι := Fin 4 ↪ ConeVars.{u} b)
    (project A) (chart A b) affine (chartEquiv A b) (chart_over A b) h (IsLocalRing.closedPoint k)
    (jacobian (relativeEquations A b)) (minor_avoidance A h scalar good b) x hb above
  exact ⟨_,he,smooth_minor (variables_card b) (project A) (chart A b) affine
    (relativeEquations A b) (chartEquiv A b) (chart_over A b) e⟩

end
end FanoThreefolds.PanelF.SpecialFamilyComparison.GM
