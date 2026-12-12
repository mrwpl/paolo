import FanoThreefolds.NativeGenusNineConstructionGraphValues
import FanoThreefolds.NativeGenusNineConstructionMixedMinors
import StacksFrontier.AlgebraicGeometry.ChartDictionary.Basic

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.GenusNine.Transversal

variable (k : Type u) [Field k] (m : Fin 3 → Bool)

private noncomputable abbrev polynomialReadout :
    Γ(Spec (.of (MvPolynomial (ULift.{u} (Fin 6)) k)), ⊤) ≃+* MvPolynomial (Fin 6) k :=
  (Scheme.ΓSpecIso (.of _)).commRingCatIsoToRingEquiv.trans (renameEquiv k Equiv.ulift).toRingEquiv

private theorem specVars_read (i : Fin 6) :
    polynomialReadout k (specVars k i) = X i := by
  rw [polynomialReadout, RingEquiv.trans_apply]
  change (renameEquiv k Equiv.ulift) ((Scheme.ΓSpecIso (.of _)).hom
    ((Scheme.ΓSpecIso (.of _)).inv (X (ULift.up i)))) = X i
  simp

theorem graphValues_map {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (w : Fin 6 → R) :
    φ ∘ graphValues m w = graphValues m (φ ∘ w) := by
  have h := expand_map φ _ _ (graphValues_expand m w)
  rw [graph_map φ m w] at h
  exact (Primitive.restrict_expand _).symm.trans (congrArg Primitive.restrict h)

private theorem map_graph_value {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    (v : Fin 6 → R) (i : Fin 14) :
    e (graphValues m v i) = graphValues m (fun j => e (v j)) i :=
  congrFun (graphValues_map m e.toRingHom v) i

private theorem read_on_open {S : Scheme.{u}} (g : (lagrangianIdeal k).subscheme ⟶ S)
    (V : S.Opens) (h : openChart k m ≤ g ⁻¹ᵁ V)
    (hg : ⊤ ≤ ((specCellIso k m).hom ≫ (openChart k m).ι ≫ g) ⁻¹ᵁ V) :
    g.appLE V (openChart k m) h ≫ (openChart k m).topIso.inv ≫ (specCellIso k m).hom.appTop =
      ((specCellIso k m).hom ≫ (openChart k m).ι ≫ g).appLE V ⊤ hg := by
  let U := openChart k m
  have a := Scheme.Hom.appLE_comp_appLE U.ι g V U ⊤ h U.ι_preimage_self.ge
  rw [Stacks.ChartDictionary.ι_appLE_top] at a
  rw [← Category.assoc, a, ← Stacks.AlgebraicGeometry.ProjTwistChain.appLE_top_top _ le_top]
  exact Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _

noncomputable def substitution :
    MvPolynomial (Fin 13) k →+* MvPolynomial (Fin 6) k :=
  (cellRing k m).toRingHom.comp (chartPresentation (lagrangianIdeal k).subschemeι (chartIndex m))

theorem substitution_surjective : Function.Surjective (substitution k m) :=
  (cellRing k m).surjective.comp (chartPresentation_surjective _ _)

theorem substitution_C (a : k) : substitution k m (C a) = C a := by
  let e := specCellIso k m
  let U := openChart k m
  let g := (lagrangianIdeal k).subschemeι ≫ projToSpecCoeff k 13
  let h₀ := (Scheme.ΓSpecIso (.of k)).inv.hom a
  change cellRing k m (chartPresentation (lagrangianIdeal k).subschemeι _ (C a)) = _
  rw [chartPresentation_C]
  change polynomialReadout k
    ((g.appLE ⊤ U le_top ≫ U.topIso.inv ≫ e.hom.appTop).hom h₀) = _
  let q := e.hom ≫ U.ι ≫ g
  have htop : (⊤ : (Spec (.of (MvPolynomial (ULift.{u} (Fin 6)) k))).Opens) ≤ q ⁻¹ᵁ ⊤ := by simp
  have triangle : g.appLE ⊤ U le_top ≫ U.topIso.inv ≫ e.hom.appTop =
      (Spec.map (CommRingCat.ofHom (C : k →+* MvPolynomial (ULift.{u} (Fin 6)) k))).appTop :=
    (read_on_open k m g ⊤ le_top htop).trans
      ((Stacks.AlgebraicGeometry.ProjTwistChain.appLE_top_top q htop).trans
        (congrArg Scheme.Hom.appTop (specCellIso_over k m)))
  rw [triangle]
  change polynomialReadout k (((Scheme.ΓSpecIso (.of k)).inv ≫ (Spec.map (CommRingCat.ofHom
    (C : k →+* MvPolynomial (ULift.{u} (Fin 6)) k))).appTop).hom a) = C a
  rw [← Scheme.ΓSpecIso_inv_naturality]
  change (renameEquiv k Equiv.ulift) ((Scheme.ΓSpecIso (.of _)).hom
    ((Scheme.ΓSpecIso (.of _)).inv (C a))) = C a
  simp

theorem substitution_dehom_X (i : Fin 14) :
    substitution k m (dehomCoeff k (chartIndex m) (X i)) =
      graphValues m (MvPolynomial.X : Fin 6 → MvPolynomial (Fin 6) k) i := by
  let U := openChart k m
  let t := chartIndex m
  let j := (lagrangianIdeal k).subschemeι
  let V := Proj.basicOpen (polyGrading k 13) (X t)
  let e := specCellIso k m
  let a := e.hom ≫ U.ι
  have hv : (a ≫ j) ⁻¹ᵁ V = ⊤ := by
    simp only [a, Scheme.Hom.comp_preimage]
    change e.hom ⁻¹ᵁ (U.ι ⁻¹ᵁ U) = ⊤
    rw [U.ι_preimage_self]
    rfl
  have hv' : ⊤ ≤ (e.hom ≫ U.ι ≫ j) ⁻¹ᵁ V := by simpa only [a, Category.assoc] using hv.ge
  have app : j.app V = j.appLE V U le_rfl := j.app_eq_appLE
  have key : j.app V ≫ U.topIso.inv ≫ e.hom.appTop = (a ≫ j).appLE V ⊤ hv.ge :=
    ((congrArg (fun f => f ≫ U.topIso.inv ≫ e.hom.appTop) app).trans
      (read_on_open k m j V le_rfl hv')).trans
        (Stacks.ChartDictionary.appLE_congr (Category.assoc e.hom U.ι j).symm V ⊤ hv' hv.ge)
  have val := chartCoords_graph m a (specVars k) hv (specCellIso_family k m)
  let v := sectionsChartEquiv k t (dehomCoeff k t (X i))
  have coord : (a ≫ j).appLE V ⊤ hv.ge v = Stacks.LinearSystemScheme.chartCoords (a ≫ j) t hv i := by
    dsimp only [v]
    rw [sectionsChartEquiv_dehomCoeff k t 1 (X i) (by simpa using X_mem_degree_one k i)]
    rfl
  change polynomialReadout k ((j.app V ≫ U.topIso.inv ≫ e.hom.appTop).hom v) = _
  rw [key, coord, val]
  have vars : (fun j => polynomialReadout k (specVars k j)) =
      (MvPolynomial.X : Fin 6 → MvPolynomial (Fin 6) k) :=
    funext (specVars_read k)
  exact (map_graph_value m (polynomialReadout k) (specVars k) i).trans
    (congrArg (fun v : Fin 6 → MvPolynomial (Fin 6) k => graphValues m v i) vars)

noncomputable def substitutionAlg : MvPolynomial (Fin 13) k →ₐ[k] MvPolynomial (Fin 6) k :=
  { substitution k m with commutes' := substitution_C k m }

end FanoThreefolds.PanelE.GenusNine.Transversal
