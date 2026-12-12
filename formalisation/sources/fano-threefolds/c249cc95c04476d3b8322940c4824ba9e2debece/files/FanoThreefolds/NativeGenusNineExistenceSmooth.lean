import FanoThreefolds.NativeGenusNineExistenceCharts
import FanoThreefolds.NativeGenusNineExistenceRegular
import FanoThreefolds.ClaudeGenusEightExistenceUnit10

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart TopologicalSpace
open FanoThreefolds.PanelE.Claude20261209.GenusEight.RChart
  (jacobian std_of_jacobian smoothRel_of_appLE span_jacobian_eq_top exists_jacobian_notMem)
universe u
namespace FanoThreefolds.PanelE.GenusNine.Existence
noncomputable section

variable (k : Type u) [Field k]
open Transversal (chartIndex)
attribute [local instance] MvPolynomial.gradedAlgebra

theorem specialize_relativeRow (L : Fin 3 → Form k) (m : Fin 3 → Bool) (i : Fin 3) :
    MvPolynomial.map (specialize k L) (relativeRow k m i) = primitiveRow m (L i) := by
  have hc : (specialize k L).comp (C : k →+* Coeff k) = RingHom.id k :=
    RingHom.ext fun a => by simp [specialize]
  change MvPolynomial.map (specialize k L) (PolynomialExtension.extend (LinearAmbient.exchange m)
    (dehomCoeff (Coeff k) (chartIndex m) (universalForm k i).val)) = _
  rw [PolynomialExtension.map_extend_specialize _ _ hc, dehom_map, map_universalForm]
  rfl

def minorOpen (m : Fin 3 → Bool) (e : Fin 3 ↪ LinearAmbient.Vars.{u}) :
    (familyIdeal k).subscheme.Opens :=
  (familyIdeal k).subscheme.basicOpen (relativeChart k m (jacobian (relativeRow k m) e))

theorem smooth_minorOpen (m : Fin 3 → Bool) (e : Fin 3 ↪ LinearAmbient.Vars.{u}) :
    SmoothOfRelativeDimension 3 ((minorOpen k m e).ι ≫ project k) := by
  let X := (familyIdeal k).subscheme
  let V := subschemeChart (familyIdeal k).subschemeι (chartIndex m)
  have hV : IsAffineOpen V := isAffineOpen_subschemeChart _ _
  let s : Γ(X,V) := relativeChart k m (jacobian (relativeRow k m) e)
  let T := Γ(X,X.basicOpen s)
  haveI : IsLocalization.Away s T := hV.isLocalization_basicOpen s
  let chartToQuotient : Γ(X,V) ≃+* relativeRing k m := (relativeChart k m).symm
  have ext := IsLocalization.isLocalization_of_base_ringEquiv
    (R := Γ(X,V)) (P := relativeRing k m) (Submonoid.powers s) T chartToQuotient
  letI : Algebra (relativeRing k m) T :=
    ((algebraMap Γ(X,V) T).comp chartToQuotient.symm.toRingHom).toAlgebra
  haveI : IsLocalization.Away (jacobian (relativeRow k m) e) T := by
    have pow : (Submonoid.powers s).map chartToQuotient =
        Submonoid.powers (jacobian (relativeRow k m) e) :=
      (Submonoid.map_powers _ _).trans (congrArg Submonoid.powers
        ((relativeChart k m).symm_apply_apply _))
    rw [pow] at ext
    exact ext
  have card : Nat.card LinearAmbient.Vars.{u} = 6 :=
    (Nat.card_congr Equiv.ulift).trans (Nat.card_fin 6)
  have std := std_of_jacobian (relativeRow k m) e T
  rw [card] at std
  let ε : Coeff k ≃+* Γ(Space k, ⊤) :=
    (Scheme.ΓSpecIso (.of (Coeff k))).symm.commRingCatIsoToRingEquiv
  have factor : (project k).appLE ⊤ V le_top ≫ X.presheaf.map (homOfLE (X.basicOpen_le s)).op =
      (project k).appLE ⊤ (X.basicOpen s) le_top := Scheme.Hom.appLE_map _ _ _
  have quotientSmooth := RingHom.locally_of (R := Coeff k) (S := T)
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 3)) _ std
  have localSmooth : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 3)
      (((project k).appLE ⊤ (X.basicOpen s) le_top).hom.comp ε.toRingHom) := by
    dsimp only [ε]
    rw [← factor, CommRingCat.hom_comp, RingHom.comp_assoc, chart_structure_map k m,
      ← RingHom.comp_assoc]
    exact quotientSmooth
  have iso := RingHom.locally_respectsIso (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 3))
  have back := iso.2 _ ε.symm localSmooth
  rw [RingHom.comp_assoc, show ε.toRingHom.comp ε.symm.toRingHom = RingHom.id _ from
    RingHom.ext ε.apply_symm_apply, RingHom.comp_id] at back
  exact smoothRel_of_appLE (project k) (X.basicOpen s) (hV.basicOpen s) 3 back

/-- Every point above the same regular original-field triple has a neighbourhood in the
universal family smooth of relative dimension three. -/
theorem smooth_near_regular_tuple [IsAlgClosed k] (L : Fin 3 → Form k) (reg : regularTuple L)
    (x : (familyIdeal k).subscheme) (atL : project k x = coefficientPoint k L (IsLocalRing.closedPoint k)) :
    ∃ V : (familyIdeal k).subscheme.Opens, x ∈ V ∧ SmoothOfRelativeDimension 3 (V.ι ≫ project k) := by
  let X := (familyIdeal k).subscheme
  have cover := (relativeChart_cover k).ge (show x ∈ ⊤ from trivial)
  obtain ⟨m, hx⟩ := Opens.mem_iSup.mp cover
  let V := subschemeChart (familyIdeal k).subschemeι (chartIndex m)
  have hV : IsAffineOpen V := isAffineOpen_subschemeChart _ _
  let P := hV.primeIdealOf ⟨x,hx⟩
  have basic (s : Γ(X,V)) : x ∈ X.basicOpen s ↔ s ∉ P.asIdeal := by
    have inv : hV.fromSpec P = x := hV.fromSpec_primeIdealOf ⟨x,hx⟩
    have test : P ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen s ↔ s ∉ P.asIdeal := by
      rw [hV.fromSpec_preimage_basicOpen]
      exact PrimeSpectrum.mem_basicOpen _ _
    have hit : hV.fromSpec P ∈ X.basicOpen s ↔ s ∉ P.asIdeal := test
    exact inv ▸ hit
  let q : Ideal (relativeRing k m) := P.asIdeal.comap (relativeChart k m).toRingHom
  haveI : q.IsPrime := Ideal.comap_isPrime _ _
  have overPoint : ∀ a ∈ RingHom.ker (specialize k L), algebraMap (Coeff k) (relativeRing k m) a ∈ q := by
    intro a ha
    change relativeChart k m (algebraMap (Coeff k) (relativeRing k m) a) ∈ P.asIdeal
    have value := RingHom.congr_fun (chart_structure_map k m) a
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at value
    rw [← value]
    by_contra hn
    have onBasic := (basic _).mpr hn
    have eqn := Scheme.basicOpen_appLE (project k) V ⊤ le_top ((Scheme.ΓSpecIso (.of (Coeff k))).inv a)
    have onBase : x ∈ V ⊓ project k ⁻¹ᵁ (Space k).basicOpen ((Scheme.ΓSpecIso (.of (Coeff k))).inv a) :=
      eqn ▸ onBasic
    have atPoint : project k x ∈ (Space k).basicOpen ((Scheme.ΓSpecIso (.of (Coeff k))).inv a) := onBase.2
    rw [atL, basicOpen_eq_of_affine (R := CommRingCat.of (Coeff k)) a] at atPoint
    exact ((coefficientPoint_mem_basicOpen k L a).mp atPoint) (RingHom.mem_ker.mp ha)
  have span : Ideal.span (Set.range (jacobian
      (fun i => MvPolynomial.map (specialize k L) (relativeRow k m i)))) = ⊤ := by
    have eqn : (fun i => MvPolynomial.map (specialize k L) (relativeRow k m i)) =
        primitiveRow m ∘ L := funext (specialize_relativeRow k L m)
    rw [eqn]
    exact span_jacobian_eq_top _ (reg m)
  have onto : Function.Surjective (specialize k L) := fun a => ⟨C a, by simp [specialize]⟩
  obtain ⟨e, he⟩ := exists_jacobian_notMem (specialize k L) onto (relativeRow k m) q overPoint span
  exact ⟨minorOpen k m e, (basic _).mpr he, smooth_minorOpen k m e⟩

end
end FanoThreefolds.PanelE.GenusNine.Existence
