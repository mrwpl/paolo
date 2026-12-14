import FanoThreefolds.NativeGenusTwelveConstructionBaseChange
import FanoThreefolds.NativeGenusSevenExistenceChartMinorPoint
import FanoThreefolds.ClaudeGenusEightExistenceUnit10

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart TopologicalSpace
open FanoThreefolds.PanelE.API20261208.GenusEight.Jets (Full)
open FanoThreefolds.PanelE.Claude20261209.GenusEight.RChart
  (jacobian std_of_jacobian smoothRel_of_appLE span_jacobian_eq_top exists_jacobian_notMem)
open FanoThreefolds.PanelE.GenusSeven.Existence (exists_chart_basicOpen_of_avoiding_primes)
universe u
namespace FanoThreefolds.PanelE.GenusTwelve.Family
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] (B : Net R)

abbrev chart (c : Column) := subschemeChart (embed B) (position c)
abbrev chartEquiv (c : Column) := suppliedChart (embed B) B (familyIdeal B).ker_subschemeι c

theorem chart_over (c : Column) :
    ((project B).appLE ⊤ (chart B c) le_top).hom.comp
      (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.toRingHom =
        (chartEquiv B c).toRingHom.comp (algebraMap R (equationAlgebra B c)) :=
  suppliedChart_over (embed B) B (familyIdeal B).ker_subschemeι c

def minorOpen (c : Column) (e : Fin 9 ↪ ChartVars.{u} c) : (total B).Opens :=
  (total B).basicOpen (chartEquiv B c (jacobian (equations B c) e))

theorem smooth_minor (c : Column) (e : Fin 9 ↪ ChartVars.{u} c) :
    SmoothOfRelativeDimension 3 ((minorOpen B c e).ι ≫ project B) := by
  let X := total B
  let V := chart B c
  have hV : IsAffineOpen V := isAffineOpen_subschemeChart (embed B) (position c)
  let s : Γ(X,V) := chartEquiv B c (jacobian (equations B c) e)
  let T := Γ(X,X.basicOpen s)
  haveI : IsLocalization.Away s T := hV.isLocalization_basicOpen s
  let E : Γ(X,V) ≃+* equationAlgebra B c := (chartEquiv B c).symm
  have ext := IsLocalization.isLocalization_of_base_ringEquiv
    (R := Γ(X,V)) (P := equationAlgebra B c) (Submonoid.powers s) T E
  letI : Algebra (equationAlgebra B c) T :=
    ((algebraMap Γ(X,V) T).comp E.symm.toRingHom).toAlgebra
  haveI : IsLocalization.Away (jacobian (equations B c) e) T := by
    have pow : (Submonoid.powers s).map E = Submonoid.powers (jacobian (equations B c) e) :=
      (Submonoid.map_powers _ _).trans (congrArg Submonoid.powers ((chartEquiv B c).symm_apply_apply _))
    rw [pow] at ext
    exact ext
  have std := std_of_jacobian (equations B c) e T
  rw [chartVars_card] at std
  let ε : R ≃+* Γ(Spec (.of R),⊤) :=
    (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
  have factor : (project B).appLE ⊤ V le_top ≫ X.presheaf.map (homOfLE (X.basicOpen_le s)).op =
      (project B).appLE ⊤ (X.basicOpen s) le_top := Scheme.Hom.appLE_map _ _ _
  have quotientSmooth := RingHom.locally_of (R := R) (S := T)
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 3)) _ std
  have localSmooth : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 3)
      (((project B).appLE ⊤ (X.basicOpen s) le_top).hom.comp ε.toRingHom) := by
    dsimp only [ε]
    rw [← factor,CommRingCat.hom_comp,RingHom.comp_assoc,chart_over B c,← RingHom.comp_assoc]
    exact quotientSmooth
  have iso := RingHom.locally_respectsIso (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 3))
  have back := iso.2 _ ε.symm localSmooth
  rw [RingHom.comp_assoc,show ε.toRingHom.comp ε.symm.toRingHom = RingHom.id _ from
    RingHom.ext ε.apply_symm_apply,RingHom.comp_id] at back
  exact smoothRel_of_appLE (project B) (X.basicOpen s) (hV.basicOpen s) 3 back

variable {k : Type u} [Field k] [IsAlgClosed k] (h : R →+* k) (onto : Function.Surjective h)

include onto in
theorem minor_avoidance (c : Column) (full : Full (equations (mapNet h B) c))
    (P : Ideal (equationAlgebra B c)) (hp : P.IsPrime)
    (containsKernel : ∀ a ∈ RingHom.ker h, algebraMap R (equationAlgebra B c) a ∈ P) :
    ∃ e, jacobian (equations B c) e ∉ P := by
  have rows : (fun i => MvPolynomial.map h (equations B c i)) = equations (mapNet h B) c :=
    funext (equations_map h B c)
  have span : Ideal.span (Set.range (jacobian
      (fun i => MvPolynomial.map h (equations B c i)))) = ⊤ := by
    rw [rows]
    exact span_jacobian_eq_top _ full
  exact @exists_jacobian_notMem R k (ChartVars.{u} c) _ _ 9 h onto (equations B c) P hp containsKernel span

include onto in
/-- Full rank on the specialized fibre supplies a smooth neighbourhood in
the total scheme at every point above this parameter. -/
theorem smooth_near (full : ∀ c, Full (equations (mapNet h B) c))
    (x : total B) (above : project B x = changeBase h (IsLocalRing.closedPoint k)) :
    ∃ V : (total B).Opens, x ∈ V ∧ SmoothOfRelativeDimension 3 (V.ι ≫ project B) := by
  have cov := (chart_cover (embed B)).ge (show x ∈ ⊤ from trivial)
  obtain ⟨c,hc⟩ := Opens.mem_iSup.mp cov
  obtain ⟨e,he⟩ := exists_chart_basicOpen_of_avoiding_primes (A := R) (K := k)
    (B := equationAlgebra B c) (X := total B) (ι := Fin 9 ↪ ChartVars.{u} c)
    (project B) (chart B c) (isAffineOpen_subschemeChart (embed B) (position c))
    (chartEquiv B c) (chart_over B c) h (IsLocalRing.closedPoint k)
    (jacobian (equations B c)) (minor_avoidance B h onto c (full c)) x hc above
  exact ⟨minorOpen B c e,he,smooth_minor B c e⟩

end
end FanoThreefolds.PanelE.GenusTwelve.Family
