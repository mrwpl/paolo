import FanoThreefolds.NativeGenusBoundSubsystemMap
import FanoThreefolds.NativeGenusBoundRatioEquiv
import Mathlib.AlgebraicGeometry.FunctionField

/-! Comparison on the intersection of two pivot opens. Both sets of
coordinates are read from the same global sections on the source. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace Module Opposite
open Stacks.ProjectiveFromSections (resT)
open Stacks.ProjectiveChart (subschemeChart)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.AlgebraicGeometry.GeneratingSectionsRestrict (nonvanishingOpen_pullbackGlobalSections)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open FanoThreefolds.PanelE.PointProjAtlas (coordRatio openCoeffHom)
open FanoThreefolds.PanelG.RegularCut (cutTwist)

universe u v
namespace FanoThreefolds.PanelE.GenusBound.Ratio
open GenericLine LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
variable {k : Type u} [Field k] {X Y Z : Scheme.{u}} {n m : ℕ}

private theorem system_generic (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y] [IsDominant f] :
    f (genericPoint X) = genericPoint Y :=
  ((tfae_isDominant_of_isIntegral f).out 1 2).mp (inferInstance : IsDominant f)

private theorem injective_on_system_open (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y]
    [IsDominant f] {U : Y.Opens} {V : X.Opens} (le : V ≤ f ⁻¹ᵁ U)
    (mem : genericPoint X ∈ V) : Function.Injective (f.appLE U V le).hom := by
  have hit : f (genericPoint X) ∈ U := le mem
  have inj : Function.Injective (Y.presheaf.germ U (f (genericPoint X)) hit).hom :=
    germ_injective_of_isIntegral Y _ hit
  have hfield : IsField (Y.presheaf.stalk (f (genericPoint X))) := by
    rw [system_generic f]
    exact Field.toIsField Y.functionField
  letI : Field (Y.presheaf.stalk (f (genericPoint X))) := hfield.toField
  have square : f.appLE U V le ≫ X.presheaf.germ V (genericPoint X) mem =
      Y.presheaf.germ U (f (genericPoint X)) hit ≫ f.stalkMap (genericPoint X) := by
    rw [Scheme.Hom.germ_stalkMap,Scheme.Hom.appLE,Category.assoc,X.presheaf.germ_res]
  have ev (c : Γ(Y,U)) :
      (X.presheaf.germ V (genericPoint X) mem).hom ((f.appLE U V le).hom c) =
      (f.stalkMap (genericPoint X)).hom ((Y.presheaf.germ U (f (genericPoint X)) hit).hom c) := by
    simpa using congrArg (fun φ => (CommRingCat.Hom.hom φ) c) square
  intro a b hab
  exact inj ((f.stalkMap (genericPoint X)).hom.injective (by rw [← ev,← ev,hab]))

private theorem change_frame {H M : Y.Modules} (e : H ≅ M) (U : Y.Opens) (x y : Γ(H,⊤))
    (c : Γ(Y,U)) (rel : resT U x = c • resT U y) :
    resT U (e.hom.app ⊤ x) = c • resT U (e.hom.app ⊤ y) := by
  have nat (v : Γ(H,⊤)) : e.hom.app U (resT U v) = resT U (e.hom.app ⊤ v) :=
    PresheafOfModules.naturality_apply e.hom.val (homOfLE (le_top : U ≤ ⊤)).op v
  exact (nat x).symm.trans ((congrArg (fun w : Γ(H,U) => e.hom.app U w) rel).trans
    ((Scheme.Modules.Hom.app_smul e.hom c (resT U y)).trans
      (congrArg (fun w : Γ(M,U) => c • w) (nat y))))

private theorem pull_ratio (π : X ⟶ Y) (H : Y.Modules) (U : Y.Opens) (W : X.Opens)
    (le : W ≤ π ⁻¹ᵁ U) (x y : Γ(H,⊤)) (c : Γ(Y,U)) (rel : resT U x = c • resT U y) :
    resT W (pullbackGlobalSections π H x) =
      (π.appLE U W le).hom c • resT W (pullbackGlobalSections π H y) := by
  have restrict (t : Γ(H,⊤)) :
      resT W (pullbackGlobalSections π H t) = pullbackSectionHom π H U W le (resT U t) := by
    rw [Stacks.PullbackUnitComparisonSection.pullbackGlobalSections_eq_pullbackSectionHom π H (by simp)]
    exact (Stacks.AlgebraicGeometry.ProjChartCocycleMatch.resTop_pullbackSectionHom π H ⊤
      (by simp) (by simp) (le_top : W ≤ ⊤) t).trans
        (pullbackSectionHom_map π H ⊤ U le_top W le (by simp) t).symm
  rw [restrict,restrict,rel]
  exact pullbackSectionHom_smul π H U W le c (resT U y)

private theorem frame_open {H M : Y.Modules} [Stacks.Ample.IsInvertibleModule Y H]
    [Stacks.Ample.IsInvertibleModule Y M] (e : H ≅ M) (x : Γ(H,⊤)) :
    nonvanishingOpen Y M (e.hom.app ⊤ x) = nonvanishingOpen Y H x :=
  Opens.ext (Stacks.Ample.nonvanishingLocus_congr e x)

private theorem chart_factor (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    (a : Fin (n+1)) (H : Y.Modules) (e : cutTwist j 1 ≅ H) (L : polyGrading k n 1) :
    let U := subschemeChart j a
    resT U (e.hom.app ⊤ (restrictForms j 1 L)) =
      normalized j a L.val • resT U (e.hom.app ⊤ (smallAmplePivotSection j a)) := by
  intro U
  let P : (AlgebraicGeometry.Proj (polyGrading k n)).Modules := twistingSheaf (polyGrading k n) 1
  let t := degreeSection (polyGrading k n) 1 L
  apply change_frame e
  exact (congrArg (fun x : Γ(cutTwist j 1,⊤) => resT U x)
    (pullbackGlobalSections_eq_pullbackSectionTop j P t).symm).trans
      (imageLinearForm_on_standardChart j a L)

private theorem chart_pivot (z : Z ⟶ AlgebraicGeometry.Proj (polyGrading k m))
    (i l : Fin (m+1)) :
    let U := subschemeChart z i
    resT U (smallAmplePivotSection z l) = coordRatio z i l • resT U (smallAmplePivotSection z i) :=
  imageLinearForm_on_standardChart z i ⟨MvPolynomial.X l,MvPolynomial.isHomogeneous_X k l⟩

private theorem coeff (π : X ⟶ Y) (s : Y ⟶ Spec (.of k)) (q : X ⟶ Spec (.of k))
    (tri : π ≫ s = q) (U : Y.Opens) (W : X.Opens) (le : W ≤ π ⁻¹ᵁ U) (c : k) :
    (π.appLE U W le).hom ((openCoeffHom s U).hom c) = (openCoeffHom q W).hom c := by
  subst q
  have eq : s.appLE ⊤ U le_top ≫ π.appLE U W le = (π ≫ s).appLE ⊤ W le_top :=
    Scheme.Hom.appLE_comp_appLE π s ⊤ U W le_top le
  exact ConcreteCategory.congr_hom eq ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)

variable (π : X ⟶ Y) (g : X ⟶ Z) (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    (z : Z ⟶ AlgebraicGeometry.Proj (polyGrading k m))
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H] (e : cutTwist j 1 ≅ H)
    (p : (Scheme.Modules.pullback g).obj (cutTwist z 1) ≅ (Scheme.Modules.pullback π).obj H)
    (a : Fin (n+1)) (i : Fin (m+1))

private theorem pivot_preimage (y : Γ(H,⊤))
    (eq : p.hom.app ⊤ (pullbackGlobalSections g (cutTwist z 1) (smallAmplePivotSection z i)) =
      pullbackGlobalSections π H y) :
    g ⁻¹ᵁ subschemeChart z i = π ⁻¹ᵁ nonvanishingOpen Y H y := by
  letI : Stacks.Ample.IsInvertibleModule X ((Scheme.Modules.pullback g).obj (cutTwist z 1)) :=
    isInvertible_pullbackObj _ _
  letI : Stacks.Ample.IsInvertibleModule X ((Scheme.Modules.pullback π).obj H) :=
    isInvertible_pullbackObj _ _
  rw [smallAmplePivot_open,← nonvanishingOpen_pullbackGlobalSections,
    ← nonvanishingOpen_pullbackGlobalSections,← frame_open p,eq]

private theorem cross_mult (L M : polyGrading k n 1) (l : Fin (m+1))
    (eqL : p.hom.app ⊤ (pullbackGlobalSections g (cutTwist z 1) (smallAmplePivotSection z i)) =
      pullbackGlobalSections π H (e.hom.app ⊤ (restrictForms j 1 L)))
    (eqM : p.hom.app ⊤ (pullbackGlobalSections g (cutTwist z 1) (smallAmplePivotSection z l)) =
      pullbackGlobalSections π H (e.hom.app ⊤ (restrictForms j 1 M)))
    (W : X.Opens) (hW : W ≤ π ⁻¹ᵁ subschemeChart j a) (hV : W ≤ g ⁻¹ᵁ subschemeChart z i) :
    (g.appLE (subschemeChart z i) W hV).hom (coordRatio z i l) *
        (π.appLE (subschemeChart j a) W hW).hom (normalized j a L.val) =
      (π.appLE (subschemeChart j a) W hW).hom (normalized j a M.val) := by
  let t := e.hom.app ⊤ (smallAmplePivotSection j a)
  let F := (Scheme.Modules.pullback π).obj H
  letI : Stacks.Ample.IsInvertibleModule X F := isInvertible_pullbackObj _ _
  have good : W ≤ nonvanishingOpen X F (pullbackGlobalSections π H t) := by
    dsimp only [t]
    rw [nonvanishingOpen_pullbackGlobalSections,frame_open e (smallAmplePivotSection j a),
      ← smallAmplePivot_open]
    exact hW
  let vs (N : polyGrading k n 1) := e.hom.app ⊤ (restrictForms j 1 N)
  have first (N : polyGrading k n 1) :
      resT W (pullbackGlobalSections π H (vs N)) =
        (π.appLE (subschemeChart j a) W hW).hom (normalized j a N.val) • resT W (pullbackGlobalSections π H t) :=
    pull_ratio π H _ W hW (vs N) t _ (chart_factor j a H e N)
  have second := change_frame p W _ _ _ (pull_ratio g (cutTwist z 1) _ W hV
    (smallAmplePivotSection z l) (smallAmplePivotSection z i) _ (chart_pivot z i l))
  rw [eqL,eqM] at second
  apply (Stacks.NonvanishingSpelling.bijective_smul X F (pullbackGlobalSections π H t) good).1
  change ((g.appLE (subschemeChart z i) W hV).hom (coordRatio z i l) *
    (π.appLE (subschemeChart j a) W hW).hom (normalized j a L.val)) •
      resT W (pullbackGlobalSections π H t) =
    (π.appLE (subschemeChart j a) W hW).hom (normalized j a M.val) •
      resT W (pullbackGlobalSections π H t)
  rw [mul_smul,← first L,← first M]
  exact second.symm

variable [IsIntegral X] [IsIntegral Y] [IsIntegral Z] [IsDominant π] [IsDominant g]
    [IsClosedImmersion z] {V : Type v} [AddCommGroup V] [Module k V]

set_option maxHeartbeats 500000 in
/-- The two systems agree on the common pivot open. Dominance on both
sides embeds the two chart rings in its ring of functions. -/
theorem system_chart_equiv (s : Y ⟶ Spec (.of k)) (complete : CompletePolarization s j)
    (tri : g ≫ z ≫ projToSpecCoeff k m = π ≫ s)
    (b : Basis (Fin (m+1)) k V) (f : V →ₗ[k] polyGrading k n 1)
    (nz : normalized j a (f (b i)).val ≠ 0)
    (ne : e.hom.app ⊤ (restrictForms j 1 (f (b i))) ≠ 0)
    (eq : ∀ l, p.hom.app ⊤ (pullbackGlobalSections g (cutTwist z 1) (smallAmplePivotSection z l)) =
      pullbackGlobalSections π H (e.hom.app ⊤ (restrictForms j 1 (f (b l))))) :
    letI := chartAlgebra j a
    letI := chartAlgebra z i
    Nonempty (subschemeChart z i) ∧
      ∃ E : chart z i ≃ₐ[k] imageRing (ratios j a f (b i)) b,
        ∀ l, E (coordRatio z i l) = imageForms (ratios j a f (b i)) b (b l) := by
  letI := chartAlgebra j a
  letI := chartAlgebra z i
  let W := (π ⁻¹ᵁ subschemeChart j a) ⊓ (g ⁻¹ᵁ subschemeChart z i)
  have hW : W ≤ π ⁻¹ᵁ subschemeChart j a := inf_le_left
  have hV : W ≤ g ⁻¹ᵁ subschemeChart z i := inf_le_right
  have mem : genericPoint X ∈ W := by
    have nzY := generic_nonvanishing H _ ne
    have left : π (genericPoint X) ∈ subschemeChart j a := by
      rw [system_generic π]
      exact chart_contains_generic j a s complete
    have right : genericPoint X ∈ g ⁻¹ᵁ subschemeChart z i := by
      rw [pivot_preimage π g z H p i _ (eq i)]
      change π (genericPoint X) ∈ nonvanishingOpen Y H (e.hom.app ⊤ (restrictForms j 1 (f (b i))))
      rw [system_generic π]
      exact nzY
    exact ⟨left,right⟩
  letI : Nonempty W := ⟨⟨_,mem⟩⟩
  letI : Algebra k Γ(X,W) := (openCoeffHom (π ≫ s) W).hom.toAlgebra
  let φ : chart j a →ₐ[k] Γ(X,W) :=
    { (π.appLE (subschemeChart j a) W hW).hom with
      commutes' := coeff π _ _ (congrArg (π ≫ ·) complete.1) _ _ hW }
  let ψ : chart z i →ₐ[k] Γ(X,W) :=
    { (g.appLE (subschemeChart z i) W hV).hom with
      commutes' := coeff g _ _ tri _ _ hV }
  have mono₁ : Function.Injective φ := injective_on_system_open π hW mem
  have mono₂ : Function.Injective ψ := injective_on_system_open g hV mem
  refine ⟨⟨⟨g (genericPoint X),hV mem⟩⟩,
    chart_equiv j a z b i f nz φ ψ mono₁ mono₂ (fun l => ?_)⟩
  exact cross_mult π g j z H e p a i _ _ l (eq i) (eq l) W hW hV

end
end FanoThreefolds.PanelE.GenusBound.Ratio
